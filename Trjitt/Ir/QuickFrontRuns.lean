import Trjitt.Ir.QuickFrontModel

/-! # The runs of a group: which slots have a window -/
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

theorem runsFrom_add (win10 : Bool) (f : Nat → UInt64) : ∀ k len q g,
    runsFrom win10 f (k + len) q g = runsFrom win10 f len (q + k) (runsFrom win10 f k q g)
  | 0, len, q, g => by rw [Nat.zero_add]; rfl
  | k + 1, len, q, g => by
    rw [show k + 1 + len = (k + len) + 1 by omega]
    show runsFrom win10 f (k + len) (q + 1) _ = runsFrom win10 f len (q + (k + 1)) (runsFrom win10 f k (q + 1) _)
    rw [runsFrom_add win10 f k len, show q + 1 + k = q + (k + 1) by omega]

theorem runsFrom_congr (win10 : Bool) (f f' : Nat → UInt64) : ∀ len q g, (∀ k, q ≤ k → k < q + len → evOf win10 (f k) = evOf win10 (f' k)) →
    runsFrom win10 f len q g = runsFrom win10 f' len q g
  | 0, _, _, _ => rfl
  | len + 1, q, g, h => by
    show runsFrom win10 f len (q + 1) (g.step win10 q (f q)) = runsFrom win10 f' len (q + 1) (g.step win10 q (f' q))
    have e : g.step win10 q (f q) = g.step win10 q (f' q) := by unfold Runs.step; rw [h q (Nat.le_refl _) (by omega)]
    rw [e]; exact runsFrom_congr win10 f f' len (q + 1) _ fun k h1 h2 => h k (by omega) (by omega)

theorem runsFrom_none (win10 : Bool) (f : Nat → UInt64) : ∀ len q, (∀ k, q ≤ k → k < q + len → isCand win10 (f k) = false) →
    runsFrom win10 f len q {} = {}
  | 0, _, _ => rfl
  | len + 1, q, h => by
    have e : ({} : Runs).step win10 q (f q) = {} := by
      have := h q (Nat.le_refl _) (by omega)
      unfold isCand at this
      unfold Runs.step
      dsimp only
      cases hc : (evOf win10 (f q)).1 with
      | none => dsimp only; congr 1; exact UInt32.zero_and
      | some x => rw [hc] at this; cases this
    show runsFrom win10 f len (q + 1) _ = _
    rw [e]; exact runsFrom_none win10 f len (q + 1) fun k h1 h2 => h k (by omega) (by omega)

theorem winOf_congr {win10 : Bool} {f f' : Nat → UInt64} {b e : Nat} (h : ∀ q, b ≤ q → q < e → evOf win10 (f q) = evOf win10 (f' q)) :
    winOf win10 f b e = winOf win10 f' b e := by
  funext q
  unfold winOf
  rw [runsFrom_congr win10 f f' (e - b) b {} fun k h1 h2 => h k h1 (by omega)]

theorem winOf_start {win10 : Bool} {f : Nat → UInt64} {b g e : Nat} (hb : b ≤ g) (hg : g ≤ e) (h : ∀ q, b ≤ q → q < g → isCand win10 (f q) = false) (q : Nat) :
    winOf win10 f b e q = winOf win10 f g e q := by
  unfold winOf
  rw [show e - b = (g - b) + (e - g) by omega, runsFrom_add, runsFrom_none win10 f (g - b) b fun k h1 h2 => h k h1 (by omega),
    show b + (g - b) = g by omega]

/-! ## What the runs keep -/

structure RunsOk (b q : Nat) (g : Runs) : Prop where
  le    : g.runs.size ≤ g.cands.size
  few   : b + g.cands.size ≤ q
  cand  : ∀ i, i < g.cands.size → b ≤ g.cands[i]!.1 ∧ g.cands[i]!.1 < q ∧ g.cands[i]!.2 < g.runs.size
  inc   : ∀ i j, i < j → j < g.cands.size → g.cands[i]!.1 < g.cands[j]!.1
  opn   : ∀ r : UInt8, r ≤ 10 → g.isOpen r = true → g.opn r.toNat < g.runs.size
  first : ∀ i j, i < j → j < g.runs.size → g.runs[i]!.first < g.runs[j]!.first
  run   : ∀ i, i < g.runs.size → g.runs[i]!.first < q ∧ g.runs[i]!.last < q ∧ g.runs[i]!.count ≤ g.cands.size ∧ g.runs[i]!.lo < 0x10000

theorem RunsOk.empty (b : Nat) : RunsOk b b {} :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun r _ h => by unfold Runs.isOpen at h; exact absurd h (by show ¬ ((0 : UInt32) >>> r.toUInt32 &&& 1 != 0) = true; rw [UInt32.zero_shiftRight]; decide), fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem u32_ext {a b : UInt32} (h : ∀ i, i < 32 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

theorem bit_shl (r : UInt8) (h : r ≤ 10) (i : Nat) : ((1 : UInt32) ◁ r.toUInt32).toBitVec.getLsbD i = decide (i = r.toNat) := by
  have hr : r.toNat ≤ 10 := h
  by_cases hi : i < 32
  · have : ∀ (r : Fin 11) (i : Fin 32), ((1 : UInt32) ◁ r.val.toUInt8.toUInt32).toBitVec.getLsbD i.val = decide (i.val = r.val) := by decide +kernel
    have := this ⟨r.toNat, by omega⟩ ⟨i, hi⟩
    simpa using this
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; symm; exact decide_eq_false (by omega)

theorem bit_open (m : UInt32) (r : UInt8) (h : r ≤ 10) : ((m ▷ r.toUInt32) &&& 1 != 0) = m.toBitVec.getLsbD r.toNat := by
  have hr : r.toNat ≤ 10 := h
  have e : (m ▷ r.toUInt32) &&& 1 = if m.toBitVec.getLsbD r.toNat then 1 else 0 := by
    apply u32_ext
    intro i hi
    show ((m >>> r.toUInt32) &&& 1).toBitVec.getLsbD i = _
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_shiftRight]
    have : ((r.toUInt32.toBitVec % 32) : BitVec 32).toNat = r.toNat := by
      rw [BitVec.toNat_umod]
      show r.toUInt32.toNat % 32 = _
      rw [UInt8.toNat_toUInt32]; omega
    rw [show m.toBitVec >>> (r.toUInt32.toBitVec % 32) = m.toBitVec >>> ((r.toUInt32.toBitVec % 32) : BitVec 32).toNat from rfl, this, BitVec.getLsbD_ushiftRight]
    have one : (1 : UInt32).toBitVec.getLsbD i = decide (i = 0) := by
      have : ∀ i : Fin 32, (1 : UInt32).toBitVec.getLsbD i.val = decide (i.val = 0) := by decide
      exact this ⟨i, hi⟩
    rw [one]
    by_cases h0 : i = 0
    · subst h0; cases hb : m.toBitVec.getLsbD r.toNat <;> simp
    · cases hb : m.toBitVec.getLsbD r.toNat
      · simp [h0]
      · simp only [h0, decide_false, Bool.and_false, ↓reduceIte, one]
  rw [e]
  cases m.toBitVec.getLsbD r.toNat <;> decide

theorem Runs.isOpen_eq (g : Runs) (r : UInt8) (h : r ≤ 10) : g.isOpen r = g.live.toBitVec.getLsbD r.toNat := bit_open g.live r h

/-- A base whose run is open has its bit already. -/
theorem open_or {m : UInt32} {r : UInt8} (h : r ≤ 10) (ho : (m ▷ r.toUInt32) &&& 1 != 0) : m ||| ((1 : UInt32) ◁ r.toUInt32) = m := by
  rw [bit_open m r h] at ho
  apply u32_ext
  intro i hi
  rw [UInt32.toBitVec_or, BitVec.getLsbD_or, bit_shl r h]
  by_cases e : i = r.toNat
  · subst e; rw [ho]; rfl
  · simp [e]

theorem set!_get! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α) (h : i < a.size) : (a.set! i v)[j]! = if i = j then v else a[j]! := by
  by_cases e : i = j
  · subst e; simp [h]
  · rw [ite_eq_right e]
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne e]

theorem push_get! {α : Type} [Inhabited α] (a : Array α) (j : Nat) (v : α) : (a.push v)[j]! = if j = a.size then v else a[j]! := by
  by_cases e : j = a.size
  · subst e; simp
  · rw [ite_eq_right e]
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push, e]

/-- What the slot of an event keeps. -/
def EvOk (win10 : Bool) (lo : UInt64) : Prop := ∀ b x y, (evOf win10 lo).1 = some (b, x, y) → b ≤ 10

theorem ev_lo {win10 : Bool} {lo : UInt64} {b : UInt8} {x y : UInt32} (h : (evOf win10 lo).1 = some (b, x, y)) : x < 0x10000 := by
  unfold evOf at h
  dsimp only at h
  split at h
  · dsimp only at h
    generalize (if (IrOpView.byte0 lo == 7) = true then IrOpView.byte3 lo else IrOpView.byte2 lo) = base at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]
      exact UInt32.lt_iff_toNat_lt.mpr (by rw [UInt16.toNat_toUInt32]; exact UInt16.toNat_lt _)
    · cases h
  · cases h

/-- The bounds of the open run of `b` with an access from `lo` to `hi`. -/
def Runs.low (g : Runs) (b : UInt8) (lo : UInt32) : UInt32 := if lo < g.runs[g.opn b.toNat]!.lo then lo else g.runs[g.opn b.toNat]!.lo
def Runs.high (g : Runs) (b : UInt8) (hi : UInt32) : UInt32 := if hi > g.runs[g.opn b.toNat]!.hi then hi else g.runs[g.opn b.toNat]!.hi

theorem Runs.access_open {g : Runs} {q : Nat} {b : UInt8} {lo hi : UInt32} (h : (g.isOpen b && decide (g.high b hi - g.low b lo ≤ 256)) = true) :
    g.access q b lo hi = { g with
      runs := g.runs.set! (g.opn b.toNat) ⟨g.runs[g.opn b.toNat]!.first, q, g.low b lo, g.high b hi, g.runs[g.opn b.toNat]!.count + 1⟩
      cands := g.cands.push (q, g.opn b.toNat) } := ite_eq_left h

theorem Runs.access_new {g : Runs} {q : Nat} {b : UInt8} {lo hi : UInt32} (h : ¬ (g.isOpen b && decide (g.high b hi - g.low b lo ≤ 256)) = true) :
    g.access q b lo hi = { g with
      runs := g.runs.push ⟨q, q, lo, hi, 1⟩, cands := g.cands.push (q, g.runs.size), opn := fun k => if k = b.toNat then g.runs.size else g.opn k } :=
  ite_eq_right h

theorem Runs.step_live (win10 : Bool) (g : Runs) (q : Nat) (lo : UInt64) :
    (g.step win10 q lo).live = (match (evOf win10 lo).1 with | some (b, _, _) => g.live ||| ((1 : UInt32) ◁ b.toUInt32) | none => g.live) &&& (evOf win10 lo).2 := by
  unfold Runs.step; dsimp only; split <;> rename_i h <;> rw [h]

theorem Runs.step_cands (win10 : Bool) (g : Runs) (q : Nat) (lo : UInt64) :
    ∃ r, (g.step win10 q lo).cands = if isCand win10 lo then g.cands.push (q, r) else g.cands := by
  unfold Runs.step isCand
  dsimp only
  cases (evOf win10 lo).1 with
  | none => exact ⟨0, rfl⟩
  | some e =>
    obtain ⟨b, x, y⟩ := e
    dsimp only [Option.isSome_some, ↓reduceIte]
    by_cases h : (g.isOpen b && decide (g.high b y - g.low b x ≤ 256)) = true
    · rw [Runs.access_open h]; exact ⟨_, rfl⟩
    · rw [Runs.access_new h]; exact ⟨_, rfl⟩

theorem RunsOk.step {win10 : Bool} {b q : Nat} {g : Runs} {lo : UInt64} (h : RunsOk b q g) (ev : EvOk win10 lo) : RunsOk b (q + 1) (g.step win10 q lo) := by
  have hl := g.step_live win10 q lo
  cases hc : (evOf win10 lo).1 with
  | none =>
    rw [hc] at hl
    have e : g.step win10 q lo = { g with live := g.live &&& (evOf win10 lo).2 } := by unfold Runs.step; dsimp only; rw [hc]
    rw [e]
    refine ⟨h.le, by have := h.few; show b + g.cands.size ≤ q + 1; omega, fun i hi => ?_, h.inc, fun r hr ho => h.opn r hr ?_, h.first, fun i hi => ?_⟩
    · have := h.cand i hi; exact ⟨this.1, by show _ < q + 1; exact Nat.lt_succ_of_lt this.2.1, this.2.2⟩
    · rw [Runs.isOpen_eq _ r hr] at ho ⊢
      dsimp only at ho
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and] at ho
      exact (Bool.and_eq_true_iff.mp ho).1
    · have := h.run i hi; exact ⟨Nat.lt_succ_of_lt this.1, Nat.lt_succ_of_lt this.2.1, this.2.2⟩
  | some e =>
    obtain ⟨r0, x, y⟩ := e
    have hr0 := ev _ _ _ hc
    have hx := ev_lo hc
    rw [hc] at hl
    have e : g.step win10 q lo = { g.access q r0 x y with live := (g.live ||| ((1 : UInt32) ◁ r0.toUInt32)) &&& (evOf win10 lo).2 } := by
      unfold Runs.step; dsimp only; rw [hc]
    have few := h.few
    have le := h.le
    have hbit : ∀ r : UInt8, r ≤ 10 → r ≠ r0 → (g.step win10 q lo).isOpen r = true → g.isOpen r = true := by
      intro r hr hne ho
      rw [Runs.isOpen_eq _ r hr] at ho ⊢
      rw [hl] at ho
      dsimp only at ho
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_or, BitVec.getLsbD_or, bit_shl r0 hr0] at ho
      have : decide (r.toNat = r0.toNat) = false := decide_eq_false fun e => hne (UInt8.toNat_inj.mp e)
      rw [this, Bool.or_false] at ho
      exact (Bool.and_eq_true_iff.mp ho).1
    rw [e] at hbit ⊢
    clear e hl
    by_cases hopen : (g.isOpen r0 && decide (g.high r0 y - g.low r0 x ≤ 256)) = true
    · rw [Runs.access_open hopen] at hbit ⊢
      have ho := (Bool.and_eq_true_iff.mp hopen).1
      have hk := h.opn r0 hr0 ho
      have hrun := h.run _ hk
      refine ⟨?_, ?_, fun i hi => ?_, fun i j hij hj => ?_, fun r hr ho => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩ <;>
        simp only [Array.size_push, Array.size_set!] at * 
      · omega
      · omega
      · rw [push_get!]
        split
        · exact ⟨by omega, by omega, hk⟩
        · have := h.cand i (by omega); exact ⟨this.1, by omega, this.2.2⟩
      · rw [push_get!, push_get!, ite_eq_right (by omega : ¬ i = g.cands.size)]
        split
        · exact (h.cand i (by omega)).2.1
        · exact h.inc i j hij (by omega)
      · by_cases er : r = r0
        · subst er; exact hk
        · exact h.opn r hr (hbit r hr er ho)
      · have := h.first i j hij hj
        rw [set!_get! _ _ _ _ hk, set!_get! _ _ _ _ hk]
        split <;> split <;> simp_all
      · have := h.run i hi
        rw [set!_get! _ _ _ _ hk]
        split
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
          show g.low r0 x < 0x10000
          unfold Runs.low
          split
          · exact hx
          · exact hrun.2.2.2
        · exact ⟨by omega, by omega, by omega, this.2.2.2⟩
    · rw [Runs.access_new hopen] at hbit ⊢
      refine ⟨?_, ?_, fun i hi => ?_, fun i j hij hj => ?_, fun r hr ho => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩ <;>
        simp only [Array.size_push] at * 
      · omega
      · omega
      · rw [push_get!]
        split
        · exact ⟨by omega, by omega, by omega⟩
        · have := h.cand i (by omega); exact ⟨this.1, by omega, by omega⟩
      · rw [push_get!, push_get!, ite_eq_right (by omega : ¬ i = g.cands.size)]
        split
        · exact (h.cand i (by omega)).2.1
        · exact h.inc i j hij (by omega)
      · by_cases er : r = r0
        · subst er; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right fun e => er (UInt8.toNat_inj.mp e)]
          have := h.opn r hr (hbit r hr er ho); omega
      · rw [push_get!, push_get!, ite_eq_right (by omega : ¬ i = g.runs.size)]
        split
        · exact (h.run i (by omega)).1
        · exact h.first i j hij (by omega)
      · rw [push_get!]
        split
        · exact ⟨by show q < q + 1; omega, by show q < q + 1; omega, by show 1 ≤ _; omega, hx⟩
        · have := h.run i (by omega); exact ⟨by omega, by omega, by omega, this.2.2.2⟩

theorem RunsOk.from {win10 : Bool} {f : Nat → UInt64} {b : Nat} : ∀ len q g, RunsOk b q g → (∀ k, q ≤ k → k < q + len → EvOk win10 (f k)) →
    RunsOk b (q + len) (runsFrom win10 f len q g)
  | 0, _, _, h, _ => h
  | len + 1, q, g, h, ev => by
    have := RunsOk.from len (q + 1) _ (h.step (ev q (Nat.le_refl _) (by omega))) fun k h1 h2 => ev k (by omega) (by omega)
    rwa [show q + (len + 1) = q + 1 + len by omega]

/-- The accesses of the runs are those of the slots. -/
theorem runsFrom_mem (win10 : Bool) (f : Nat → UInt64) (x : Nat) : ∀ len q g,
    (∃ c ∈ (runsFrom win10 f len q g).cands, c.1 = x) ↔ (∃ c ∈ g.cands, c.1 = x) ∨ (q ≤ x ∧ x < q + len ∧ isCand win10 (f x) = true)
  | 0, q, g => ⟨.inl, fun h => h.resolve_right fun h => by omega⟩
  | len + 1, q, g => by
    show (∃ c ∈ (runsFrom win10 f len (q + 1) (g.step win10 q (f q))).cands, c.1 = x) ↔ _
    rw [runsFrom_mem win10 f x len (q + 1)]
    obtain ⟨r, e⟩ := g.step_cands win10 q (f q)
    rw [e]
    cases hc : isCand win10 (f q) with
    | true =>
      simp only [↓reduceIte, Array.mem_push]
      constructor
      · rintro (⟨c, hc | rfl, rfl⟩ | h)
        · exact .inl ⟨c, hc, rfl⟩
        · exact .inr ⟨Nat.le_refl _, by show q < _; omega, hc⟩
        · exact .inr ⟨by omega, by omega, h.2.2⟩
      · rintro (⟨c, hc, rfl⟩ | h)
        · exact .inl ⟨c, .inl hc, rfl⟩
        · by_cases e : x = q
          · exact .inl ⟨_, .inr rfl, e.symm⟩
          · exact .inr ⟨by omega, by omega, h.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr ⟨by omega, by omega, h.2.2⟩
      · rintro (h | h)
        · exact .inl h
        · by_cases e : x = q
          · subst e; rw [hc] at h; exact absurd h.2.2 Bool.false_ne_true
          · exact .inr ⟨by omega, by omega, h.2.2⟩

theorem winOf_isSome {win10 : Bool} {f : Nat → UInt64} {b e q : Nat} :
    (winOf win10 f b e q).isSome = true ↔ b ≤ q ∧ q < e ∧ isCand win10 (f q) = true := by
  unfold winOf
  dsimp only
  rw [Option.isSome_map, Array.find?_isSome]
  have := runsFrom_mem win10 f q (e - b) b {}
  simp only [Array.not_mem_empty, false_and, exists_false, false_or] at this
  simp only [beq_iff_eq, this]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩

/-- An access finds its run by its number. -/
theorem find_cand {b q : Nat} {g : Runs} (h : RunsOk b q g) {i : Nat} (hi : i < g.cands.size) :
    (g.cands.find? fun c => c.1 == g.cands[i]!.1) = some g.cands[i]! := by
  have e : g.cands[i]! = g.cands[i] := getElem!_pos g.cands i hi
  rw [Array.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, hi, e.symm, fun j hj => ?_⟩
  have := h.inc j i hj hi
  rw [← getElem!_pos g.cands j (by omega)]
  simp; omega

/-- The runs of the group from `b` to `e`, and their windows. -/
def runsOf (win10 : Bool) (f : Nat → UInt64) (b e : Nat) : Runs := runsFrom win10 f (e - b) b {}
def winsOf (g : Runs) : List Bool := windowsFrom g.runs g.runs.size 0 none none
/-- What an access adds whose run has window `w` and begins at `lo`. -/
def addOf (w : Bool) (lo : UInt32) : UInt64 := (if w then 274 else 18) - ((lo.toUInt64 ◁ 48) ^^^ 0x8000000000000000)

theorem winOf_eq (win10 : Bool) (f : Nat → UInt64) (b e q : Nat) :
    winOf win10 f b e q = ((runsOf win10 f b e).cands.find? fun c => c.1 == q).map
      fun c => addOf (winsOf (runsOf win10 f b e))[c.2]! (runsOf win10 f b e).runs[c.2]!.lo := rfl

/-- A slab whose accesses are rewritten one by one is the finished group. -/
theorem grouped_of {win10 : Bool} {f out : Nat → UInt64} {b e : Nat} (hbe : b ≤ e) (ev : ∀ k, b ≤ k → k < e → EvOk win10 (f k)) (G : Runs)
    (hG : G = runsOf win10 f b e)
    (h1 : ∀ j, j < G.cands.size → out G.cands[j]!.1 = winLo (f G.cands[j]!.1) (addOf (winsOf G)[G.cands[j]!.2]! G.runs[G.cands[j]!.2]!.lo))
    (h2 : ∀ q, (∀ j, j < G.cands.size → G.cands[j]!.1 ≠ q) → out q = f q) (q : Nat) :
    out q = if b ≤ q ∧ q < e then grouped win10 f b e q else f q := by
  have ok : RunsOk b e G := by
    have := RunsOk.from (win10 := win10) (f := f) (e - b) b {} (RunsOk.empty b) fun k h1 h2 => ev k h1 (by omega)
    rw [show b + (e - b) = e by omega] at this
    rw [hG]; exact this
  by_cases hq : ∃ j, j < G.cands.size ∧ G.cands[j]!.1 = q
  · obtain ⟨j, hj, rfl⟩ := hq
    have hc := ok.cand j hj
    rw [ite_eq_left ⟨hc.1, hc.2.1⟩, h1 j hj]
    unfold grouped
    rw [winOf_eq, ← hG, find_cand ok hj]
    rfl
  · have hq : ∀ j, j < G.cands.size → G.cands[j]!.1 ≠ q := fun j hj e => hq ⟨j, hj, e⟩
    rw [h2 q hq]
    have : winOf win10 f b e q = none := by
      rw [winOf_eq, ← hG, Option.map_eq_none_iff, Array.find?_eq_none]
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hc
      have := hq j hj
      rw [getElem!_pos _ j hj] at this
      simpa using this
    unfold grouped
    rw [this]
    split <;> rfl

#trjitt_verify_axioms winOf_start
#trjitt_verify_axioms winOf_congr
#trjitt_verify_axioms winOf_isSome

end Trjitt.Ir.QuickFront
