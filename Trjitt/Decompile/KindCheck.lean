-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindGraph
import Trjitt.Decompile.KindShare

/-!
# The check of a merged graph

For every node the certificate says what the program's state is, in the node's parameters (`KSt`). `chk` starts there and follows
the program instruction by instruction: each one is settled by what is known, or is the node's next operation, on the same operands. A branch that
is not the program's only tells its two sides apart, and a load that is not the program's only tells what is there.
At a jump the state must be what the certificate says of the target. Nothing here trusts who made the graph; `KindSound.lean`
proves what an accepted one is worth.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- A word of the program's memory that is known. -/
structure Cell where
  a : Vl
  w : MemWidth
  x : Vl
  deriving DecidableEq, Repr, Inhabited

/-- `lo ≤ a ≤ hi`. -/
structure Bnd where
  a : Vl
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- A suspended caller. Where it goes on may be a variable: then one body serves several callers, and asks before it returns. -/
structure KFrame where
  ret : Vl
  r6 : Option Vl
  r7 : Option Vl
  r8 : Option Vl
  r9 : Option Vl
  r10 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- What is known of the program's state. -/
structure KSt where
  pc : Nat
  regs : Array (Option Vl)
  /-- Innermost first. -/
  frames : List KFrame
  /-- `none`: nobody asks. -/
  units : Option Vl
  cells : List Cell
  /-- Address ranges where the program has stored and the graph has not. -/
  stale : List (Nat × Nat)
  bnds : List Bnd
  /-- Address ranges that are still as the run found them: of the stack and the heap, which are zero, and of the facts. -/
  zero : List (Nat × Nat)
  /-- Variables so far. -/
  n : Nat
  /-- How often a way was here before, for whoever builds a graph. It says nothing of the program. -/
  visit : Nat := 0
  deriving Repr, Inhabited

def KSt.reg (σ : KSt) (r : Reg) : Option Vl := σ.regs.getD r.toNat none
def KSt.set (σ : KSt) (r : Reg) (x : Option Vl) : KSt := { σ with regs := σ.regs.setIfInBounds r.toNat x }

/-! ## Where an address may be -/

/-- `x + d` for a number between `lo` and `hi`, if it does not wrap. -/
def shiftBnd (lo hi : Nat) (d : UInt64) : Option (Nat × Nat) :=
  if hi + d.toNat < 2 ^ 64 then some (lo + d.toNat, hi + d.toNat)
  else if 2 ^ 64 ≤ lo + d.toNat then some (lo + d.toNat - 2 ^ 64, hi + d.toNat - 2 ^ 64)
  else none

def findBnd (i : Nat) (c : UInt64) : List Bnd → Option (Nat × Nat)
  | [] => none
  | b :: l =>
    match b.a with
    | .v j c' => if i = j then shiftBnd b.lo.toNat b.hi.toNat (c - c') else findBnd i c l
    | .k _ => findBnd i c l

/-- `shiftBnd` for bounds that are words: two additions and their carries. -/
def shiftBndU (lo hi d : UInt64) : Option (Nat × Nat) :=
  if lo ≤ hi then
    if d ≤ hi + d then some ((lo + d).toNat, (hi + d).toNat)
    else if lo + d < d then some ((lo + d).toNat, (hi + d).toNat) else none
  else shiftBnd lo.toNat hi.toNat d

theorem shiftBndU_eq (lo hi d : UInt64) : shiftBndU lo hi d = shiftBnd lo.toNat hi.toNat d := by
  unfold shiftBndU
  split
  · rename_i h
    rw [UInt64.le_iff_toNat_le] at h
    have h1 := lo.toNat_lt; have h2 := hi.toNat_lt; have h3 := d.toNat_lt
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    unfold shiftBnd
    by_cases c1 : hi.toNat + d.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt (by omega : lo.toNat + d.toNat < 2 ^ 64), ite_eq_left (by omega), ite_eq_left c1]
    · have e1 : (hi.toNat + d.toNat) % 2 ^ 64 = hi.toNat + d.toNat - 2 ^ 64 := by omega
      rw [e1, ite_eq_right (by omega), ite_eq_right c1]
      by_cases c2 : 2 ^ 64 ≤ lo.toNat + d.toNat
      · have e2 : (lo.toNat + d.toNat) % 2 ^ 64 = lo.toNat + d.toNat - 2 ^ 64 := by omega
        rw [e2, ite_eq_left (by omega), ite_eq_left c2]
      · rw [Nat.mod_eq_of_lt (by omega : lo.toNat + d.toNat < 2 ^ 64), ite_eq_right (by omega), ite_eq_right c2]
  · rfl

def findBndFast (i : Nat) (c : UInt64) : List Bnd → Option (Nat × Nat)
  | [] => none
  | b :: l =>
    match b.a with
    | .v j c' => if i = j then shiftBndU b.lo b.hi (c - c') else findBndFast i c l
    | .k _ => findBndFast i c l

@[csimp] theorem findBnd_eq_fast : @findBnd = @findBndFast := by
  funext i c l
  induction l with
  | nil => rfl
  | cons b l ih => unfold findBnd findBndFast; rw [ih]; simp only [shiftBndU_eq]

/-- The least and greatest value of `a`. -/
def KSt.span (σ : KSt) : Vl → Option (Nat × Nat)
  | .k c => some (c.toNat, c.toNat)
  | .v i c => findBnd i c σ.bnds

/-- Two accesses that cannot touch. The same variable: their distance decides, where neither wraps. -/
def KSt.apart (σ : KSt) (a : Vl) (la : Nat) (b : Vl) (lb : Nat) : Bool :=
  match σ.span a, σ.span b with
  | some (l, h), some (l', h') =>
    decide (h + la ≤ l' ∨ h' + lb ≤ l) ||
      match a, b with
      | .v i _, .v j _ => decide (i = j ∧ (l + la ≤ l' ∨ l' + lb ≤ l))
      | _, _ => false
  | _, _ => false

/-- An access that no stale byte is in. -/
def KSt.fresh (σ : KSt) (a : Vl) (la : Nat) : Bool :=
  σ.stale.isEmpty || match σ.span a with
    | some (l, h) => σ.stale.all fun s => decide (h + la ≤ s.1 ∨ s.2 ≤ l)
    | none => false

/-- No range has a byte in `[l, h)`. -/
def freeOf (l h : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | s :: z => if s.2 ≤ l then freeOf l h z else if h ≤ s.1 then freeOf l h z else false

theorem freeOf_eq (l h : Nat) : ∀ z : List (Nat × Nat), freeOf l h z = z.all fun s => decide (h ≤ s.1 ∨ s.2 ≤ l)
  | [] => rfl
  | s :: z => by
    unfold freeOf
    rw [List.all_cons, freeOf_eq l h z]
    by_cases h1 : s.2 ≤ l <;> by_cases h2 : h ≤ s.1 <;> simp [h1, h2]

def KSt.freshFast (σ : KSt) (a : Vl) (la : Nat) : Bool :=
  if σ.stale.isEmpty then true else match σ.span a with
    | some (l, h) => freeOf l (h + la) σ.stale
    | none => false

@[csimp] theorem KSt.fresh_eq_fast : @KSt.fresh = @KSt.freshFast := by
  funext σ a la
  unfold KSt.fresh KSt.freshFast
  cases σ.stale.isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_or, Bool.false_eq_true, ite_false]
    split <;> rename_i h <;> simp only [h, freeOf_eq]

/-! ### One access against all known words

The place of the one is looked up once; that of a word is two additions (`farVar`), and nothing is allocated. -/

/-- `la` bytes from somewhere in `[l, h]`, and `lb` bytes from somewhere in `[l', h']`, never touch. -/
@[inline] def gapU (l h l' h' la lb : UInt64) : Bool :=
  if la ≤ l' && h ≤ l' - la then true else lb ≤ l && h' ≤ l - lb

theorem gapU_eq (l h l' h' la lb : UInt64) : gapU l h l' h' la lb = decide (h.toNat + la.toNat ≤ l'.toNat ∨ h'.toNat + lb.toNat ≤ l.toNat) := by
  have key : ∀ x y z : UInt64, (decide (x ≤ y) && decide (z ≤ y - x)) = decide (z.toNat + x.toNat ≤ y.toNat) := by
    intro x y z
    rw [← Bool.decide_and, decide_eq_decide]
    constructor
    · rintro ⟨h1, h2⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1] at h2
      rw [UInt64.le_iff_toNat_le] at h1
      omega
    · intro h
      have h1 : x ≤ y := by rw [UInt64.le_iff_toNat_le]; omega
      refine ⟨h1, ?_⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1]; omega
  unfold gapU
  rw [key, key]
  by_cases h1 : h.toNat + la.toNat ≤ l'.toNat <;> simp [h1]

/-- The bound that `findBnd` uses. -/
def bndOf (i : Nat) : List Bnd → Option Bnd
  | [] => none
  | b :: l => match b.a with
    | .v j _ => if i = j then some b else bndOf i l
    | .k _ => bndOf i l

theorem findBnd_of (i : Nat) (c : UInt64) : ∀ l : List Bnd, findBnd i c l = (bndOf i l).bind fun b => match b.a with
    | .v _ c' => shiftBnd b.lo.toNat b.hi.toNat (c - c')
    | .k _ => none
  | [] => rfl
  | b :: l => by
    unfold findBnd bndOf
    split
    · rename_i h
      split
      · simp only [Option.bind_some, h]
      · exact findBnd_of i c l
    · exact findBnd_of i c l

/-- `KSt.apart` for a variable with the bound `b` and `c`, against `lb` bytes in `[l', h']`. `same`: that has the variable too. -/
def farBnd (b : Option Bnd) (c la : UInt64) (same : Bool) (l' h' lb : UInt64) : Bool :=
  match b with
  | none => false
  | some b => match b.a with
    | .k _ => false
    | .v _ c' =>
      if b.lo ≤ b.hi then
        if c - c' ≤ b.hi + (c - c') || b.lo + (c - c') < c - c' then
          if gapU (b.lo + (c - c')) (b.hi + (c - c')) l' h' la lb then true else
          if same then gapU (b.lo + (c - c')) (b.lo + (c - c')) l' l' la lb else false
        else false
      else match shiftBnd b.lo.toNat b.hi.toNat (c - c') with
        | some (l, h) => decide (h + la.toNat ≤ l'.toNat ∨ h'.toNat + lb.toNat ≤ l) || (same && decide (l + la.toNat ≤ l'.toNat ∨ l'.toNat + lb.toNat ≤ l))
        | none => false

theorem or_and_ite (p q r : Bool) : (if p = true then true else if q = true then r else false) = (p || (q && r)) := by cases p <;> cases q <;> rfl

theorem farBnd_eq (i : Nat) (c la : UInt64) (same : Bool) (l' h' lb : UInt64) (t : List Bnd) : farBnd (bndOf i t) c la same l' h' lb = match findBnd i c t with
    | some (l, h) => decide (h + la.toNat ≤ l'.toNat ∨ h'.toNat + lb.toNat ≤ l) || (same && decide (l + la.toNat ≤ l'.toNat ∨ l'.toNat + lb.toNat ≤ l))
    | none => false := by
  rw [findBnd_of]
  unfold farBnd
  cases bndOf i t with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    cases b.a with
    | k => rfl
    | v j c' =>
      simp only [← shiftBndU_eq]
      unfold shiftBndU
      split
      · by_cases h1 : c - c' ≤ b.hi + (c - c')
        · simp only [h1, decide_true, Bool.true_or, ite_true, or_and_ite, gapU_eq]
        · simp only [h1, decide_false, Bool.false_or, ite_false, decide_eq_true_eq]
          split
          · simp only [or_and_ite, gapU_eq]
          · rfl
      · rfl

/-- It is variable `i` and a constant. -/
@[inline] def Vl.has (x : Vl) (i : Nat) : Bool := match x with
  | .v j _ => i == j
  | .k _ => false

def farU (bnds : List Bnd) (a : Vl) (la : UInt64) (b : Vl) (l' h' lb : UInt64) : Bool :=
  match a with
  | .k c => gapU c c l' h' la lb
  | .v i c => farBnd (bndOf i bnds) c la (b.has i) l' h' lb

theorem farU_eq {σ : KSt} {b : Vl} {l' h' : UInt64} (hb : σ.span b = some (l'.toNat, h'.toNat)) (a : Vl) (la lb : UInt64) :
    farU σ.bnds a la b l' h' lb = σ.apart a la.toNat b lb.toNat := by
  unfold farU KSt.apart
  rw [hb]
  cases a with
  | k c => simp [gapU_eq, KSt.span]
  | v i c =>
    simp only [farBnd_eq, KSt.span]
    split
    · rename_i h; rw [h]; cases b with
      | k => simp [Vl.has]
      | v j d => by_cases e : i = j <;> simp [Vl.has, e]
    · rename_i h; rw [h]

/-- `lastChanged` for the cells that `lb` bytes at `a` touch. `v`: a variable, and `b` its bound: known words lie behind few pointers, and one after the other. -/
def lastTouched (bnds : List Bnd) (a : Vl) (l' h' lb : UInt64) : List Cell → (i n v : Nat) → Option Bnd → Nat
  | [], _, n, _, _ => n
  | c :: l, i, n, v, b => match c.a with
    | .k d => lastTouched bnds a l' h' lb l (i + 1) (if gapU d d l' h' c.w.bytes lb then n else i + 1) v b
    | .v w d =>
      if w = v then lastTouched bnds a l' h' lb l (i + 1) (if farBnd b d c.w.bytes (a.has w) l' h' lb then n else i + 1) v b
      else let b := bndOf w bnds; lastTouched bnds a l' h' lb l (i + 1) (if farBnd b d c.w.bytes (a.has w) l' h' lb then n else i + 1) w b

theorem lastTouched_eq (bnds : List Bnd) (a : Vl) (l' h' lb : UInt64) : ∀ (l : List Cell) (i n v : Nat) (b : Option Bnd), b = bndOf v bnds →
    lastTouched bnds a l' h' lb l i n v b = lastChanged (fun c => farU bnds c.a c.w.bytes a l' h' lb) l i n
  | [], _, _, _, _, _ => rfl
  | c :: l, i, n, v, b, hb => by
    unfold lastTouched lastChanged
    split
    · rename_i d h
      rw [lastTouched_eq bnds a l' h' lb l _ _ _ _ hb]
      simp only [farU, h]
    · rename_i w d h
      split
      · rename_i e
        rw [lastTouched_eq bnds a l' h' lb l _ _ _ _ hb, hb, ← e]
        simp only [farU, h]
      · dsimp only
        rw [lastTouched_eq bnds a l' h' lb l _ _ _ _ rfl]
        simp only [farU, h]

/-- The cells that `lb` bytes at `a` do not touch. -/
def clearCells (bnds : List Bnd) (a : Vl) (l' h' lb : UInt64) (cells : List Cell) : List Cell :=
  let far := fun c : Cell => farU bnds c.a c.w.bytes a l' h' lb
  match lastTouched bnds a l' h' lb cells 0 0 0 (bndOf 0 bnds) with
  | 0 => cells
  | n => remake far (fun c => if far c then [c] else []) n cells []

theorem clearCells_filter (bnds : List Bnd) (a : Vl) (l' h' lb : UInt64) (cells : List Cell) :
    clearCells bnds a l' h' lb cells = filterShare (fun c => farU bnds c.a c.w.bytes a l' h' lb) cells := by
  unfold clearCells filterShare flatMapShare
  rw [lastTouched_eq bnds a l' h' lb cells 0 0 0 _ rfl]
  cases lastChanged (fun c => farU bnds c.a c.w.bytes a l' h' lb) cells 0 0 <;> rfl

theorem clearCells_eq {σ : KSt} {a : Vl} {l h : Nat} (hs : σ.span a = some (l, h)) (hl : l < 2 ^ 64) (hh : h < 2 ^ 64) (lb : UInt64) (cells : List Cell) :
    clearCells σ.bnds a (.ofNat l) (.ofNat h) lb cells = cells.filter fun c => σ.apart c.a c.w.bytes.toNat a lb.toNat := by
  rw [clearCells_filter, filterShare_eq]
  congr 1
  funext c
  exact farU_eq (by rw [hs, UInt64.toNat_ofNat_of_lt' hl, UInt64.toNat_ofNat_of_lt' hh]) _ _ _

theorem apart_none {σ : KSt} {a : Vl} (hs : σ.span a = none) (x : Vl) (la lb : Nat) : σ.apart x la a lb = false := by
  unfold KSt.apart; rw [hs]; cases σ.span x <;> rfl

def KSt.find (σ : KSt) (a : Vl) (w : MemWidth) : Option Vl :=
  (σ.cells.find? fun c => decide (c.a = a ∧ c.w = w)).map (·.x)

def findK (d : UInt64) (w : MemWidth) : List Cell → Option Vl
  | [] => none
  | c :: l => match c.a with
    | .k e => if e = d then if c.w = w then some c.x else findK d w l else findK d w l
    | .v .. => findK d w l

def findV (i : Nat) (d : UInt64) (w : MemWidth) : List Cell → Option Vl
  | [] => none
  | c :: l => match c.a with
    | .v j e => if e = d then if j = i then if c.w = w then some c.x else findV i d w l else findV i d w l else findV i d w l
    | .k _ => findV i d w l

def KSt.findFast (σ : KSt) (a : Vl) (w : MemWidth) : Option Vl :=
  match a with
  | .k d => findK d w σ.cells
  | .v i d => findV i d w σ.cells

@[csimp] theorem KSt.find_eq_fast : @KSt.find = @KSt.findFast := by
  funext σ a w
  unfold KSt.find KSt.findFast
  cases a with
  | k d =>
    dsimp only
    induction σ.cells with
    | nil => rfl
    | cons c l ih =>
      unfold findK
      rw [← ih, List.find?_cons]
      obtain ⟨a, w', x⟩ := c
      cases a <;> by_cases h1 : w' = w <;> simp [h1]
      rename_i e; by_cases h2 : e = d <;> simp [h2]
  | v i d =>
    dsimp only
    induction σ.cells with
    | nil => rfl
    | cons c l ih =>
      unfold findV
      rw [← ih, List.find?_cons]
      obtain ⟨a, w', x⟩ := c
      cases a <;> by_cases h1 : w' = w <;> simp [h1]
      rename_i j e; by_cases h2 : e = d <;> by_cases h3 : j = i <;> simp [h2, h3]

/-- Forget what a store may change. -/
def KSt.kill (σ : KSt) (a : Vl) (w : MemWidth) : KSt :=
  { σ with cells := σ.cells.filter fun c => σ.apart c.a c.w.bytes.toNat a w.bytes.toNat }

def KSt.killFast (σ : KSt) (a : Vl) (w : MemWidth) : KSt :=
  match σ.span a with
  | none => { σ with cells := [] }
  | some (l, h) => if l < 2 ^ 64 ∧ h < 2 ^ 64 then { σ with cells := clearCells σ.bnds a (.ofNat l) (.ofNat h) w.bytes σ.cells } else σ.kill a w

@[csimp] theorem KSt.kill_eq_fast : @KSt.kill = @KSt.killFast := by
  funext σ a w
  unfold KSt.killFast
  split
  · rename_i hs; unfold KSt.kill; simp [apart_none hs]
  · rename_i l h hs
    split
    · rename_i hb; rw [clearCells_eq hs hb.1 hb.2]; rfl
    · rfl

/-- The bounds of all variables but `i`. -/
def dropBnd (i : Nat) (l : List Bnd) : List Bnd := l.filter fun b => match b.a with | .v j _ => j != i | .k _ => false

def dropBndFast (i : Nat) (l : List Bnd) : List Bnd := filterShare (fun b => match b.a with | .v j _ => j != i | .k _ => false) l

@[csimp] theorem dropBnd_eq_fast : @dropBnd = @dropBndFast := by
  funext i l; exact (filterShare_eq _ l).symm

/-- `lo ≤ a ≤ hi` is known, and what was. A variable has one bound: the new one takes the old one's place, and nothing changes where it says nothing new. -/
def KSt.bound (σ : KSt) (a : Vl) (lo hi : UInt64) : KSt :=
  match a with
  | .k _ => σ
  | .v i _ => match σ.span a with
    | some (l, h) => if lo.toNat ≤ l ∧ h ≤ hi.toNat then σ else
        { σ with bnds := ⟨a, if l ≤ lo.toNat then lo else .ofNat l, if hi.toNat ≤ h then hi else .ofNat h⟩ :: dropBnd i σ.bnds }
    | none => { σ with bnds := ⟨a, lo, hi⟩ :: dropBnd i σ.bnds }

/-! ## Arithmetic that needs no operation -/

/-- What the result is, if it is a constant or a variable and a constant. `none`: the graph must have the operation. -/
def fold (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : Vl) : Option Vl :=
  match w32, op, a, b with
  | false, .mov, _, b => some b
  | false, .add, .k a, .k b => some (.k (a + b))
  | false, .add, .v i a, .k b => some (.v i (a + b))
  | false, .add, .k a, .v i b => some (.v i (b + a))
  | false, .sub, .v i a, .k b => if imm && ver.swapSubImm then none else some (.v i (a - b))
  | false, .sub, .v i a, .v j b => if i = j ∧ imm = false then some (.k (a - b)) else none
  | w32, op, .k a, .k b => (aluV ver w32 imm op a b).map .k
  | _, _, _, _ => none

/-- The greatest value of `w` bytes. -/
def top (w : MemWidth) : UInt64 := match w with | .b1 => 0xff | .b2 => 0xffff | .b4 => 0xffffffff | .b8 => 0xffffffffffffffff

/-! ## One instruction -/

/-- One suspended caller frame at a mid-run entry (`call_depth >= 1`), innermost first. -/
structure MidwayFrame where
  ret : Nat
  r10 : UInt64
  /-- Saved `r6..r9` values pinned as constants (indices `0..3`). -/
  pins : Array (Option UInt64) := #[]
  /-- Saved register indices in `0..3` (for `r6..r9`) that nobody reads again. -/
  dead : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- A place in the middle of a run where a graph may begin, and what it counts on there: some registers,
    zero or more suspended caller frames (`frames`, innermost first), and some words of memory. -/
structure Midway where
  pc : Nat
  /-- Registers that hold this value. -/
  pins : Array (Option UInt64) := #[]
  /-- Registers that the graph says nothing of: nobody reads them again. -/
  dead : List Nat := []
  words : List (UInt64 × MemWidth × UInt64) := []
  /-- Suspended caller frames at `pc`, innermost first (`[]` at call depth 0). -/
  frames : List MidwayFrame := []
  deriving Repr, Inhabited

/-- Handover cut-point for synthesizing `G_pre` (`entry -> head_pc`): when `σ` reaches `pc`
    with empty `stale`, untouched `[hoBase, hoBase + bytes)` on the stack, and call frames
    matching `frames` (innermost first `(returnPc, savedR10)`), `G_pre` stores `r0..r10`,
    any `savedR6..r9` of `frames`, and `handoverMagic` into `[hoBase ..)` and exits cleanly. -/
structure HandoverCut where
  pc : Nat
  hoBase : UInt64
  frames : List (Nat × UInt64) := []
  deriving DecidableEq, Repr, Inhabited

def handoverMagic : UInt64 := 0x484F4E444F564552

def HandoverCut.words (c : HandoverCut) : Nat := 12 + 4 * c.frames.length
def HandoverCut.bytes (c : HandoverCut) : Nat := 8 * c.words
def HandoverCut.sentinelAddr (c : HandoverCut) : UInt64 :=
  c.hoBase + (8 * (11 + 4 * c.frames.length)).toUInt64

/-- Limits of the memory a dropped store may be to: the stack and the heap, from their lowest address. -/
structure Lims where
  stack : Nat
  heap : Nat
  /-- No region ends where another starts: words that lie side by side are then in one. -/
  solid : Bool := false
  /-- Facts: pieces of the memory as every run finds it that the graph is for, by their address. Who starts a run answers for them (`Starts`). -/
  facts : List (Nat × ByteArray) := []
  /-- Where the graph begins, if that is not the program's entry. Then nothing is known of the stack and the heap, and the facts are what the run finds there. -/
  entry : Option Midway := none
  /-- Optional handover cut-point for synthesizing `G_pre` (`entry -> head_pc`). -/
  cut : Option HandoverCut := none

def HandoverCut.stackOk (L : Lims) (c : HandoverCut) : Bool :=
  decide (0x200000000 ≤ c.hoBase.toNat ∧ c.hoBase.toNat + c.bytes ≤ 0x200000000 + L.stack ∧ 0x200000000 + L.stack < 2 ^ 64)

/-- The entire stack slice `[c.hoBase, 0x200000000 + L.stack)` is still untouched zero in `σ.zero`. -/
def KSt.cutAboveFree (L : Lims) (σ : KSt) (c : HandoverCut) : Bool :=
  σ.zero.any fun s => decide (s.1 ≤ c.hoBase.toNat ∧ 0x200000000 + L.stack ≤ s.2)

/-- At an early `.exit` when `L.cut = some c`, the handover sentinel word is still untouched zero. -/
def cutExitOk (L : Lims) (σ : KSt) : Bool :=
  match L.cut with
  | none => true
  | some c =>
    c.stackOk L &&
    σ.zero.any (fun s => decide (s.1 ≤ c.sentinelAddr.toNat ∧ c.sentinelAddr.toNat + 8 ≤ s.2)) &&
    σ.fresh (.k c.sentinelAddr) 8

/-- Extract saved `r6..r9` values for suspended frames matching `cfs` (innermost first). -/
def cutFrameVals : List KFrame → List (Nat × UInt64) → Option (List Vl)
  | [], [] => some []
  | kf :: kfs, (ret, r10) :: cfs =>
    if kf.ret == .k ret.toUInt64 && decide (ret < 2 ^ 64) && kf.r10 == r10 then
      match kf.r6, kf.r7, kf.r8, kf.r9, cutFrameVals kfs cfs with
      | some v6, some v7, some v8, some v9, some rest => some (v6 :: v7 :: v8 :: v9 :: rest)
      | _, _, _, _, _ => none
    else none
  | _, _ => none

/-- Values to spill at `c.hoBase` for a verified handover cut: `r0..r10`, each frame's `r6..r9`, and `handoverMagic`. -/
def cutVals (L : Lims) (σ : KSt) (c : HandoverCut) : Option (List Vl) :=
  if σ.pc == c.pc && σ.stale.isEmpty && c.stackOk L && σ.cutAboveFree L c then
    match (List.range 11).mapM (fun r => σ.regs.getD r none), cutFrameVals σ.frames c.frames with
    | some rs, some fs => some (rs ++ fs ++ [.k handoverMagic])
    | _, _ => none
  else none

/-- Consecutive 8-byte stores writing `vs` to `[hoBase, hoBase + 8 * vs.length)`. -/
def cutStores (hoBase : UInt64) (vs : List Vl) : List GOp :=
  vs.mapIdx fun i x => .store .b8 (.k (hoBase + (8 * i).toUInt64)) x

/-- `[c, c + w)` is stack or heap. -/
def Lims.own (L : Lims) (c w : Nat) : Bool :=
  decide (0x200000000 ≤ c ∧ c + w ≤ 0x200000000 + L.stack) || decide (0x300000000 ≤ c ∧ c + w ≤ 0x300000000 + L.heap)

/-- `[c, c + n)` is in one of the facts. -/
def Lims.given (L : Lims) (c n : Nat) : Bool := L.facts.any fun f => decide (f.1 ≤ c ∧ c + n ≤ f.1 + f.2.size)

/-- The byte that a run finds at an address: the stack and the heap are zero, and of the rest the facts tell. -/
def Lims.byte (L : Lims) (a : Nat) : UInt8 :=
  if L.own a 1 then 0 else match L.facts.find? fun f => decide (f.1 ≤ a ∧ a < f.1 + f.2.size) with
    | some f => f.2.get! (a - f.1)
    | none => 0

/-- `w` bytes that a run finds, as a number. -/
def Lims.word (L : Lims) (c : Nat) (w : MemWidth) : UInt64 := readRegionBytes ⟨0, ⟨((List.range w.bytes.toNat).map fun i => L.byte (c + i)).toArray⟩, false⟩ w 0

def offV (off : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt off.toInt)

def KSt.next (σ : KSt) (pc : Nat) : KSt := { σ with pc := pc, units := σ.units.map (·.plus (0 - 1)) }
def KSt.def (σ : KSt) (r : Reg) : KSt := { σ.set r (some (.v σ.n 0)) with n := σ.n + 1 }

def commutes : AluOp → Bool
  | .add | .mul | .or | .and | .xor => true
  | _ => false

/-- The same operation on the same operands: whether the second was in the instruction matters only in version 2, and some
operations take their operands in either order. -/
def sameAlu (ver : Version) (op : AluOp) (imm : Bool) (a b : Vl) (imm' : Bool) (a' b' : Vl) : Bool :=
  (imm == imm' && a == a' && b == b') || (!ver.enablePqr && op != .uhmul && ((a == a' && b == b') || (commutes op && a == b' && b == a')))

/-- An operation that can not fail. -/
def calm : AluOp → Bool
  | .add | .sub | .mul | .or | .and | .lsh | .rsh | .neg | .xor | .mov | .arsh => true
  | _ => false

/-- The graph has no operation for this one: its result is not known. -/
def KSt.lose (σ : KSt) (op : AluOp) (d : Reg) (t : GTree) : Option (KSt × GTree) := if calm op then some (σ.set d none, t) else none

/-- A range for the result of an operation, from the ranges of its operands. -/
def KSt.reach (σ : KSt) (w32 : Bool) (op : AluOp) (a b : Vl) : Option (Nat × Nat) :=
  match w32, op, σ.span a, σ.span b, b with
  | false, .add, some (l, h), some (l', h'), _ => if h + h' < 2 ^ 64 then some (l + l', h + h') else none
  | false, .mul, some (l, h), some (l', h'), _ => if h * h' < 2 ^ 64 then some (l * l', h * h') else none
  | false, .and, some (l, h), some (_, h'), .k s => some (l - (2 ^ 64 - 1 - s.toNat), min h h')
  | false, .and, _, some (_, h'), _ => some (0, h')
  | false, .rsh, some (_, h), _, .k s => if s < 64 then some (0, h / 2 ^ s.toNat) else none
  | false, .lsh, some (l, h), _, .k s => if s < 64 ∧ h * 2 ^ s.toNat < 2 ^ 64 then some (l * 2 ^ s.toNat, h * 2 ^ s.toNat) else none
  | true, .mov, _, _, _ => some (0, 2 ^ 32 - 1)
  | _, _, _, _, _ => none

/-- The state with the result of an operation as a new variable. -/
def KSt.gain (σ : KSt) (w32 : Bool) (op : AluOp) (a b : Vl) : KSt :=
  match σ.reach w32 op a b with
  | some (l, h) => if h < 2 ^ 64 then ({ σ with n := σ.n + 1 }).bound (.v σ.n 0) (.ofNat l) (.ofNat h) else { σ with n := σ.n + 1 }
  | none => { σ with n := σ.n + 1 }

/-- No number up to `h` has a bit that the mask does not have. -/
def covers (h : Nat) (m : UInt64) : Bool := (2 ^ (h.log2 + 1) - 1) &&& m.toNat == 2 ^ (h.log2 + 1) - 1

/-- An operation that leaves a value as it is: nothing is added, moved or masked away, or the value has no more than 32 bits anyway. -/
def KSt.still (σ : KSt) (ver : Version) (w32 : Bool) (op : AluOp) (a b : Vl) : Option Vl :=
  match w32, op, b with
  | false, .or, .k c | false, .xor, .k c | false, .lsh, .k c | false, .rsh, .k c => if c = 0 then some a else none
  | false, .mul, .k c => if c = 1 then some a else if c = 0 then some b else none
  | false, .or, b => if a = .k 0 then some b else none
  | false, .xor, b => if a = .k 0 then some b else none
  | false, .and, .v _ _ | false, .mul, .v _ _ => if a = .k 0 then some a else none
  | false, .and, .k m => (σ.span a).bind fun s => if covers s.2 m = true then some a else none
  | true, .and, .k m => (σ.span a).bind fun s => if s.2 < 2 ^ 32 ∧ covers s.2 m = true then some a else none
  | true, .mov, b => (σ.span b).bind fun s => if s.2 < 2 ^ 32 ∧ ver.explicitSignExt = false then some b else none
  | _, _, _ => none

/-- A result that has one value only. -/
def KSt.lone (σ : KSt) (w32 : Bool) (op : AluOp) (a b : Vl) : Option Vl :=
  if w32 then none else (σ.reach false op a b).bind fun s => if s.1 = s.2 ∧ s.2 < 2 ^ 64 then some (.k (.ofNat s.2)) else none

/-- `fold`, with what is known of the operands: what a copy, a mask or an extension to 64 bits does not change stays the same value. -/
def KSt.foldIn (σ : KSt) (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : Vl) : Option Vl :=
  match fold ver w32 imm op a b with
  | some x => some x
  | none => match σ.still ver w32 op a b with
    | some x => some x
    | none => σ.lone w32 op a b

/-- The graph has no operation for this one, or not here: it needs none, or its result is not known. A graph that has the operation is followed there: whoever wrote it may
have known less. -/
def KSt.mild (σ : KSt) (ver : Version) (w32 imm : Bool) (op : AluOp) (d : Reg) (a b : Vl) (t : GTree) : Option (KSt × GTree) :=
  match σ.foldIn ver w32 imm op a b with
  | some x => some (σ.set d (some x), t)
  | none => σ.lose op d t

/-- An operation of two operands, and the rest of the tree. -/
def stepAlu (ver : Version) (σ : KSt) (w32 imm : Bool) (op : AluOp) (d : Reg) (a b : Option Vl) (t : GTree) : Option (KSt × GTree) :=
  match a, b with
  | some a, some b =>
    match fold ver w32 imm op a b with
    | some x => some (σ.set d (some x), t)
    | none =>
      match t with
      | .op (.alu w32' imm' op' a' b') t' => if w32 = w32' ∧ op = op' ∧ (w32 = false ∨ ver.explicitSignExt = false) ∧ sameAlu ver op imm a b imm' a' b' = true then
          some ((σ.gain w32 op a b).set d (some (.v σ.n 0)), t') else σ.mild ver w32 imm op d a b t
      -- the graph asks about an operand first
      | .br _ .gt x (.k _) .miss _ => if op = .add ∧ (x = a ∨ x = b) then none else σ.mild ver w32 imm op d a b t
      | _ => σ.mild ver w32 imm op d a b t
  | _, _ => σ.lose op d t

/-- A word that nothing has written yet: what a run finds there, if that is known. -/
def KSt.first (L : Lims) (σ : KSt) (a : Vl) (w : MemWidth) : Option UInt64 :=
  match a with
  | .k c => if σ.zero.any fun s => decide (s.1 ≤ c.toNat ∧ c.toNat + w.bytes.toNat ≤ s.2) then
      if L.own c.toNat w.bytes.toNat then some 0 else if L.given c.toNat w.bytes.toNat then some (L.word c.toNat w) else none
    else none
  | .v _ _ => none

/-- How far `a` is behind `b`, when both have the same variable. -/
def Vl.behind : Vl → Vl → Option UInt64
  | .k a, .k b => some (a - b)
  | .v i a, .v j b => if i = j then some (a - b) else none
  | _, _ => none

/-- A known word that the `w` bytes at `a` are part of: its value, how long it is, and at which byte. -/
def KSt.around (σ : KSt) (a : Vl) (w : MemWidth) : Option (Vl × Nat × Nat) :=
  σ.cells.findSome? fun c => match a.behind c.a with
    | some d => if d.toNat + w.bytes.toNat ≤ c.w.bytes.toNat then some (c.x, c.w.bytes.toNat, d.toNat) else none
    | none => none

/-- `d + w ≤ n`, for widths. -/
theorem within_iff (d : UInt64) (w n : MemWidth) : (w.bytes ≤ n.bytes ∧ d ≤ n.bytes - w.bytes) ↔ d.toNat + w.bytes.toNat ≤ n.bytes.toNat := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1] at h2
    rw [UInt64.le_iff_toNat_le] at h1
    omega
  · intro h
    have h1 : w.bytes ≤ n.bytes := by rw [UInt64.le_iff_toNat_le]; omega
    refine ⟨h1, ?_⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1]; omega

def aroundK (a : UInt64) (w : UInt64) : List Cell → Option (Vl × Nat × Nat)
  | [] => none
  | c :: l => match c.a with
    | .k b => if w ≤ c.w.bytes then if a - b ≤ c.w.bytes - w then some (c.x, c.w.bytes.toNat, (a - b).toNat) else aroundK a w l else aroundK a w l
    | .v .. => aroundK a w l

def aroundV (i : Nat) (a : UInt64) (w : UInt64) : List Cell → Option (Vl × Nat × Nat)
  | [] => none
  | c :: l => match c.a with
    | .v j b => if w ≤ c.w.bytes then if a - b ≤ c.w.bytes - w then if i = j then some (c.x, c.w.bytes.toNat, (a - b).toNat) else aroundV i a w l else aroundV i a w l else aroundV i a w l
    | .k _ => aroundV i a w l

def KSt.aroundFast (σ : KSt) (a : Vl) (w : MemWidth) : Option (Vl × Nat × Nat) :=
  match a with
  | .k a => aroundK a w.bytes σ.cells
  | .v i a => aroundV i a w.bytes σ.cells

@[csimp] theorem KSt.around_eq_fast : @KSt.around = @KSt.aroundFast := by
  funext σ a w
  unfold KSt.around KSt.aroundFast
  cases a with
  | k a =>
    dsimp only
    induction σ.cells with
    | nil => rfl
    | cons c l ih =>
      unfold aroundK
      rw [← ih, List.findSome?_cons]
      obtain ⟨b, w', x⟩ := c
      cases b with
      | v => rfl
      | k b =>
        simp only [Vl.behind, ← within_iff]
        by_cases h1 : w.bytes ≤ w'.bytes <;> by_cases h2 : a - b ≤ w'.bytes - w.bytes <;> simp [h1, h2]
  | v i a =>
    dsimp only
    induction σ.cells with
    | nil => rfl
    | cons c l ih =>
      unfold aroundV
      rw [← ih, List.findSome?_cons]
      obtain ⟨b, w', x⟩ := c
      cases b with
      | k => rfl
      | v j b =>
        simp only [Vl.behind, ← within_iff]
        by_cases h3 : i = j <;> by_cases h1 : w.bytes ≤ w'.bytes <;> by_cases h2 : a - b ≤ w'.bytes - w.bytes <;> simp [h1, h2, h3]

/-- The graph has the operation `o`, which the program has not: a new variable. -/
def KSt.eat (σ : KSt) (o : GOp) (t : GTree) : Option (Vl × KSt × GTree) :=
  match t with
  | .op o' t => if o = o' then some (.v σ.n 0, { σ with n := σ.n + 1 }, t) else none
  | _ => none

/-- `x` without what is behind its first `w` bytes. -/
def maskOp (x : Vl) (w : MemWidth) : GOp := if w = .b4 then .alu true true .mov (.k 0) x else .alu false true .and x (.k (top w))

/-- `w` bytes from byte `i` of a known word of `n`: the graph shifts and masks it, where that is needed. -/
def stepPart (σ : KSt) (w : MemWidth) (d : Reg) (x : Vl) (n i : Nat) (t : GTree) : Option (KSt × GTree) :=
  match x with
  | .k c => some (σ.set d (some (.k ((c >>> (8 * i).toUInt64) &&& top w))), t)
  | .v .. =>
    (if i = 0 then some (x, σ, t) else σ.eat (.alu false true .rsh x (.k (8 * i).toUInt64)) t).bind fun q =>
      (if i + w.bytes.toNat = n then some q else q.2.1.eat (maskOp q.1 w) q.2.2).map fun q => ((q.2.1.set d (some q.1)).bound q.1 0 (top w), q.2.2)

def stepLoad (L : Lims) (σ : KSt) (w : MemWidth) (d : Reg) (a : Option Vl) (t : GTree) : Option (KSt × GTree) :=
  match a with
  | none => none
  | some a =>
    match σ.find a w with
    | some x => some (σ.set d (some x), t)
    | none =>
      match σ.first L a w with
      | some c => some (σ.set d (some (.k c)), t)
      | none =>
      let part := match σ.around a w with
        | some (x, n, i) => match stepPart σ w d x n i t with
          | some q => some q
          | none => some (σ.set d none, t)
        | none => match σ.span a with
          | some (l, h) => if L.own l (h + w.bytes.toNat - l) then some (σ.set d none, t) else none
          | none => none
      match t with
      | .op (.load w' a') t =>
        if w = w' ∧ a = a' ∧ σ.fresh a w.bytes.toNat = true then
          some (({ σ.def d with cells := ⟨a, w, .v σ.n 0⟩ :: σ.cells }).bound (.v σ.n 0) 0 (top w), t)
        else part
      | _ => part

/-- A cell for what was stored: the whole word, or a value that fits. -/
def KSt.stored (σ : KSt) (a : Vl) (w : MemWidth) (x : Vl) : List Cell :=
  match w, x with
  | .b8, x => [⟨a, .b8, x⟩]
  | w, .k c => [⟨a, w, .k (c &&& top w)⟩]
  | w, x => match σ.span x with
    | some (_, h) => if h ≤ (top w).toNat then [⟨a, w, x⟩] else []
    | none => []

/-- The program has stored in `[l, h)`, the graph has not. -/
def spillIn (z : List (Nat × Nat)) (l h : Nat) : List (Nat × Nat) := if z.any fun s => decide (s.1 ≤ l ∧ h ≤ s.2) then z else (l, h) :: z
def KSt.spill (σ : KSt) (l h : Nat) : KSt := { σ with stale := spillIn σ.stale l h }

/-- A store to the stack or heap that the graph leaves out. `τ`: the state after it, but for that. -/
def dropStore (L : Lims) (τ : KSt) (w : MemWidth) (a : Vl) (t : GTree) : Option (KSt × GTree) :=
  match τ.span a with
  | some (l, h) => if L.own l (h + w.bytes.toNat - l) then some (τ.spill l (h + w.bytes.toNat), t) else none
  | none => none

/-- What of the ranges is left without `[l, h)`. -/
def cutRange (l h : Nat) (z : List (Nat × Nat)) : List (Nat × Nat) := z.flatMap fun s => [(s.1, min s.2 l), (max s.1 h, s.2)].filter fun s => decide (s.1 < s.2)

def cutRangeFast (l h : Nat) (z : List (Nat × Nat)) : List (Nat × Nat) :=
  flatMapShare (fun s => decide (s.1 < s.2) && (if s.2 ≤ l then decide (s.2 ≤ h) else decide (h ≤ s.1) && decide (l ≤ s.1)))
    (fun s => if s.1 < min s.2 l then (s.1, min s.2 l) :: (if max s.1 h < s.2 then [(max s.1 h, s.2)] else []) else if max s.1 h < s.2 then [(max s.1 h, s.2)] else []) z

@[csimp] theorem cutRange_eq_fast : @cutRange = @cutRangeFast := by
  funext l h z
  unfold cutRange cutRangeFast
  rw [flatMapShare_eq]
  · congr 1; funext s
    by_cases h1 : s.1 < min s.2 l <;> by_cases h2 : max s.1 h < s.2 <;> simp only [List.filter_cons, List.filter_nil, h1, h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  · rintro ⟨a, b⟩ hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
    obtain ⟨h0, h1⟩ := hs
    split at h1
    · rw [decide_eq_true_eq] at h1
      rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.min_eq_left (by omega)]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.max_eq_left (by omega)]

/-- What is still zero after a store. -/
def KSt.cutZero (σ : KSt) (w : MemWidth) (a : Vl) : List (Nat × Nat) :=
  match σ.span a with
  | some (l, h) => cutRange l (h + w.bytes.toNat) σ.zero
  | none => []

/-- What is known after a store. -/
def KSt.put (σ : KSt) (w : MemWidth) (a : Vl) (x : Option Vl) : KSt :=
  { σ with cells := (match x with | some x => σ.stored a w x | none => []) ++ (σ.kill a w).cells, zero := σ.cutZero w a }

def stepStore (L : Lims) (σ : KSt) (w : MemWidth) (a x : Option Vl) (t : GTree) : Option (KSt × GTree) :=
  match a with
  | some a =>
    match t with
    | .op (.store w' a' x') t' => if w = w' ∧ a = a' ∧ x = some x' then some (σ.put w a x, t') else dropStore L (σ.put w a x) w a t
    | _ => dropStore L (σ.put w a x) w a t
  | none => none

def pushFrame (σ : KSt) (ret : Nat) (bump : UInt64) : Option KSt :=
  match σ.reg 10 with
  | some (.k c) => some { σ.set 10 (some (.k (c + bump))) with frames := ⟨.k ret.toUInt64, σ.reg 6, σ.reg 7, σ.reg 8, σ.reg 9, c⟩ :: σ.frames }
  | _ => none

def popFrame (σ : KSt) : Option (KSt × Nat) :=
  match σ.frames with
  | [] => none
  | f :: l => match f.ret with
    | .k ret => some ({ ((((σ.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9).set 10 (some (.k f.r10)) with frames := l }, ret.toNat)
    | .v .. => none

/-- Variable `i` is worth `z`. -/
def Vl.put (i : Nat) (z : UInt64) : Vl → Vl
  | .k c => .k c
  | .v j c => if j = i then .k (z + c) else .v j c

def KFrame.put (i : Nat) (z : UInt64) (f : KFrame) : KFrame :=
  { f with ret := f.ret.put i z, r6 := f.r6.map (.put i z), r7 := f.r7.map (.put i z), r8 := f.r8.map (.put i z), r9 := f.r9.map (.put i z) }

def KSt.learn (σ : KSt) (i : Nat) (z : UInt64) : KSt :=
  { σ with regs := σ.regs.map (·.map (.put i z)), frames := σ.frames.map (.put i z), units := σ.units.map (.put i z),
           cells := σ.cells.map fun c => ⟨c.a.put i z, c.w, c.x.put i z⟩, bnds := σ.bnds.map fun b => ⟨b.a.put i z, b.lo, b.hi⟩ }

theorem Vl.put_other {x : Vl} {i : Nat} (h : x.has i = false) (z : UInt64) : x.put i z = x := by
  cases x with
  | k => rfl
  | v j c => simp only [Vl.has, beq_eq_false_iff_ne, ne_eq] at h; unfold Vl.put; exact ite_eq_right fun e => h e.symm

def KSt.learnFast (σ : KSt) (i : Nat) (z : UInt64) : KSt :=
  { σ with regs := σ.regs.map (·.map (.put i z)), frames := σ.frames.map (.put i z), units := σ.units.map (.put i z),
           cells := mapShare (fun c => if c.a.has i then false else !c.x.has i) (fun c => ⟨c.a.put i z, c.w, c.x.put i z⟩) σ.cells,
           bnds := mapShare (fun b => !b.a.has i) (fun b => ⟨b.a.put i z, b.lo, b.hi⟩) σ.bnds }

@[csimp] theorem KSt.learn_eq_fast : @KSt.learn = @KSt.learnFast := by
  funext σ i z
  unfold KSt.learn KSt.learnFast
  rw [mapShare_eq, mapShare_eq]
  · intro b h; simp only [Bool.not_eq_true'] at h; simp only [Vl.put_other h]
  · intro c h
    split at h
    · cases h
    · rename_i h1; simp only [Bool.not_eq_true'] at h; simp only [Vl.put_other (by simpa using h1), Vl.put_other h]

/-- What a branch says on the side where `a` equals the constant `b`. -/
def Vl.swap (i j : Nat) (z : UInt64) : Vl → Vl
  | .k c => .k c
  | .v l c => if l = i then .v j (z + c) else .v l c
def KFrame.swap (i j : Nat) (z : UInt64) (f : KFrame) : KFrame :=
  { f with ret := f.ret.swap i j z, r6 := f.r6.map (.swap i j z), r7 := f.r7.map (.swap i j z), r8 := f.r8.map (.swap i j z), r9 := f.r9.map (.swap i j z) }
/-- Variable `i` is worth variable `j` and `z`. -/
def KSt.swap (σ : KSt) (i j : Nat) (z : UInt64) : KSt :=
  { σ with regs := σ.regs.map (·.map (.swap i j z)), frames := σ.frames.map (.swap i j z), units := σ.units.map (.swap i j z),
           cells := σ.cells.map fun c => ⟨c.a.swap i j z, c.w, c.x.swap i j z⟩, bnds := σ.bnds.map fun b => ⟨b.a.swap i j z, b.lo, b.hi⟩ }

theorem Vl.swap_other {x : Vl} {i : Nat} (h : x.has i = false) (j : Nat) (z : UInt64) : x.swap i j z = x := by
  cases x with
  | k => rfl
  | v l c => simp only [Vl.has, beq_eq_false_iff_ne, ne_eq] at h; unfold Vl.swap; exact ite_eq_right fun e => h e.symm

def KSt.swapFast (σ : KSt) (i j : Nat) (z : UInt64) : KSt :=
  { σ with regs := σ.regs.map (·.map (.swap i j z)), frames := σ.frames.map (.swap i j z), units := σ.units.map (.swap i j z),
           cells := mapShare (fun c => if c.a.has i then false else !c.x.has i) (fun c => ⟨c.a.swap i j z, c.w, c.x.swap i j z⟩) σ.cells,
           bnds := mapShare (fun b => !b.a.has i) (fun b => ⟨b.a.swap i j z, b.lo, b.hi⟩) σ.bnds }

@[csimp] theorem KSt.swap_eq_fast : @KSt.swap = @KSt.swapFast := by
  funext σ i j z
  unfold KSt.swap KSt.swapFast
  rw [mapShare_eq, mapShare_eq]
  · intro b h; simp only [Bool.not_eq_true'] at h; simp only [Vl.swap_other h]
  · intro c h
    split at h
    · cases h
    · rename_i h1; simp only [Bool.not_eq_true'] at h; simp only [Vl.swap_other (by simpa using h1), Vl.swap_other h]
def KSt.equal (σ : KSt) (a b : Vl) : KSt :=
  match a, b with
  | .v i c, .k y => σ.learn i (y - c)
  | .v i c, .v j d => if j < i then σ.swap i j (d - c) else if i < j then σ.swap j i (c - d) else σ
  | _, _ => σ

/-- `x + d ≤ y`, as numbers: a bound for `x` where `y` has one, and the other way round. -/
def KSt.under (σ : KSt) (x y : Vl) (d : Nat) : KSt :=
  let τ := match σ.span y with
    | some (_, h) => if d ≤ h ∧ h < 2 ^ 64 then σ.bound x 0 (.ofNat (h - d)) else σ
    | none => σ
  match σ.span x with
  | some (l, _) => if l + d < 2 ^ 64 then τ.bound y (.ofNat (l + d)) 0xffffffffffffffff else τ
  | none => τ

/-- `y ≤ a` as signed numbers: where `y` is not negative, `a` is neither. -/
def KSt.signed (σ : KSt) (a : Vl) (y : UInt64) : KSt := if y.toNat < 2 ^ 63 then σ.bound a y 0x7fffffffffffffff else σ

/-- `a` is not `y`: where `y` is the least or the greatest value that `a` can have, there is one less. -/
def KSt.unlike (σ : KSt) (a : Vl) (y : UInt64) : KSt :=
  match σ.span a with
  | some (l, h) => if y.toNat = l then σ.bound a (y + 1) 0xffffffffffffffff else if y.toNat = h then σ.bound a 0 (y - 1) else σ
  | none => σ

/-- What a branch says on one side (`yes`: it was taken). -/
def KSt.side (σ : KSt) (w32 : Bool) (c : JmpCond) (a b : Vl) (yes : Bool) : KSt :=
  if w32 then σ else
  match c, yes with
  | .eq, true | .ne, false => σ.equal a b
  | .le, true | .gt, false => σ.under a b 0
  | .ge, true | .lt, false => σ.under b a 0
  | .lt, true | .ge, false => σ.under a b 1
  | .gt, true | .le, false => σ.under b a 1
  | .sge, true | .slt, false | .sgt, true | .sle, false => match b with
    | .k y => σ.signed a y
    | .v .. => σ
  | .ne, true | .eq, false => match b with
    | .k y => σ.unlike a y
    | .v .. => σ
  | _, _ => σ

inductive Next where
  | one (σ : KSt) (t : GTree)
  | two (σ : KSt) (t : GTree) (τ : KSt) (u : GTree)
  | halt

/-- One instruction of the program from `σ`, with the tree from here on. `none`: refused. -/
def kstep (P : VerifiedProgram) (L : Lims) (σ : KSt) (t : GTree) : Option Next :=
  if σ.pc ≥ P.numSlots then none else
  match P.insns[σ.pc]! with
  | none => none
  | some i =>
    let nx := σ.pc + i.slots
    let go (q : Option (KSt × GTree)) : Option Next := q.map fun (σ, t) => .one (σ.next nx) t
    match i with
    | .alu64Imm op d imm => if d.toNat < 10 then go (stepAlu P.version σ false true op d (if op = .mov then some (.k 0) else σ.reg d) (some (.k (sext32To64 imm))) t) else none
    | .alu64Reg op d s => if d.toNat < 10 then go (stepAlu P.version σ false false op d (if op = .mov then some (.k 0) else σ.reg d) (σ.reg s) t) else none
    | .alu32Imm op d imm => if d.toNat < 10 then go (stepAlu P.version σ true true op d (if op = .mov then some (.k 0) else σ.reg d) (some (.k (sext32To64 imm))) t) else none
    | .alu32Reg op d s => if d.toNat < 10 then go (stepAlu P.version σ true false op d (if op = .mov then some (.k 0) else σ.reg d) (σ.reg s) t) else none
    | .endian e d =>
      if d.toNat < 10 then
        match σ.reg d, t with
        | some (.k c), t => go (some (σ.set d (some (.k (evalEndian e c))), t))
        | some a, .op (.endian e' a') t' => if e = e' ∧ a = a' then go (some (σ.def d, t')) else go (some (σ.set d none, t))
        | _, t => go (some (σ.set d none, t))
      else none
    | .lddw d c => if d.toNat < 10 then go (some (σ.set d (some (.k c)), t)) else none
    | .ldx w d s off => if d.toNat < 10 then go (stepLoad L σ w d ((σ.reg s).map (·.plus (offV off))) t) else none
    | .stx w d s off => go (stepStore L σ w ((σ.reg d).map (·.plus (offV off))) (σ.reg s) t)
    | .stImm w d off imm => go (stepStore L σ w ((σ.reg d).map (·.plus (offV off))) (some (.k (sext32To64 imm))) t)
    | .ja off => some (.one (σ.next (jumpTargetPc σ.pc off)) t)
    | .jcc64Imm c d off imm => branch σ false c (σ.reg d) (some (.k (sext32To64 imm))) (jumpTargetPc σ.pc off) nx t
    | .jcc64Reg c d s off => branch σ false c (σ.reg d) (σ.reg s) (jumpTargetPc σ.pc off) nx t
    | .jcc32Imm c d off imm => branch σ true c (σ.reg d) (some (.k (sext32To64 imm))) (jumpTargetPc σ.pc off) nx t
    | .jcc32Reg c d s off => branch σ true c (σ.reg d) (σ.reg s) (jumpTargetPc σ.pc off) nx t
    | .callImm tgt =>
      if tgt ≥ P.numSlots || P.insns[tgt]!.isNone || σ.frames.length + 1 ≥ P.cfg.maxCallDepth || nx ≥ 2 ^ 64 then none
      else (pushFrame σ nx (callFrameBump P.version P.cfg)).map fun σ => .one (σ.next tgt) t
    | .callReg r =>
      match σ.reg r with
      | some (.k a) =>
        let tgt := (a - P.cfg.textVaddr).toNat / 8
        if a < P.cfg.textVaddr || tgt ≥ P.numSlots || σ.frames.length + 1 ≥ P.cfg.maxCallDepth || nx ≥ 2 ^ 64 then none
        else (pushFrame σ nx (callFrameBump P.version P.cfg)).map fun σ => .one (σ.next tgt) t
      | _ => none
    | .exit =>
      match popFrame σ with
      | some (τ, ret) => some (.one (τ.next ret) t)
      | none =>
        match t with
        | .done r u => if σ.frames = [] ∧ σ.reg 0 = some r ∧ σ.units.map (·.plus (0 - 1)) = some u then some .halt else none
        | _ => none
    | .callSyscall _ => none
where
  branch (σ : KSt) (w32 : Bool) (c : JmpCond) (a b : Option Vl) (taken nx : Nat) (t : GTree) : Option Next :=
    match a, b with
    | some (.k x), some (.k y) => some (.one (σ.next (if jccV w32 c x y then taken else nx)) t)
    | some a, some b =>
      match t with
      | .br w32' c' a' b' yes no => if w32 = w32' ∧ c = c' ∧ a = a' ∧ b = b' then
          some (.two ((σ.side w32 c a b true).next taken) yes ((σ.side w32 c a b false).next nx) no) else none
      | _ => none
    | _, _ => none

/-! ## Arriving at a node -/

/-- `x` in the target's parameters is `y` here. -/
def Vl.sub (args : Array Vl) : Vl → Vl
  | .k c => .k c
  | .v i c => (args.getD i (.k 0)).plus c

def entReg (args : Array Vl) (want have_ : Option Vl) : Bool :=
  match want with
  | none => true
  | some x => have_ == some (x.sub args)

def entFrame (args : Array Vl) (f g : KFrame) : Bool :=
  f.ret.sub args == g.ret && f.r10 == g.r10 && entReg args f.r6 g.r6 && entReg args f.r7 g.r7 && entReg args f.r8 g.r8 && entReg args f.r9 g.r9

/-- What the certificate says of the target (`τ`) holds in the state `σ`, when the parameters are `args`. -/
def entails (σ τ : KSt) (args : Array Vl) : Bool :=
  σ.pc == τ.pc && args.size == τ.n && args.all (·.ok σ.n) && τ.regs.size == 11 &&
  (List.range 11).all (fun r => entReg args (τ.regs.getD r none) (σ.regs.getD r none)) &&
  σ.frames.length == τ.frames.length && (τ.frames.zip σ.frames).all (fun q => entFrame args q.1 q.2) &&
  entReg args τ.units σ.units &&
  τ.cells.all (fun c => σ.find (c.a.sub args) c.w == some (c.x.sub args)) &&
  σ.stale.all (fun s => τ.stale.any fun t => decide (t.1 ≤ s.1 ∧ s.2 ≤ t.2)) &&
  τ.zero.all (fun s => σ.zero.any fun t => decide (t.1 ≤ s.1 ∧ s.2 ≤ t.2)) &&
  τ.bnds.all (fun b => match σ.span (b.a.sub args) with | some (l, h) => decide (b.lo.toNat ≤ l ∧ h ≤ b.hi.toNat) | none => false)

/-! ## System calls -/

/-- What somebody reads, step by step: `n` bytes that nobody looks at here, or a word on which the rest depends. -/
inductive Rd where
  | stop
  | take (a : UInt64) (n : Nat) (k : Rd)
  | look (a : UInt64) (k : UInt64 → Rd)

/-- All that is read, where every word that is looked at is known (`ld`). -/
def Rd.run (ld : UInt64 → Option UInt64) : Rd → Option (List (UInt64 × Nat))
  | .stop => some []
  | .take a n k => (k.run ld).map ((a, n) :: ·)
  | .look a k => match ld a with
    | some v => ((k v).run ld).map ((a, 8) :: ·)
    | none => none

/-- `f 0`, `f 1` and so on, `n` times. -/
def Rd.each (f : Nat → Rd → Rd) (n : Nat) (k : Rd) : Rd := (List.range n).foldr f k

/-- **A call into another program**, as the runtime reads it from `r1` to `r5`: the instruction, its accounts and its data, the records of the accounts, and the seeds of the signers.
`rust`: `sol_invoke_signed_rust`, else `sol_invoke_signed_c`. What the accounts themselves hold is not the stack's or the heap's. -/
def invokeRd (rust : Bool) (r1 r2 r3 r4 r5 : UInt64) : Rd :=
  let seeds : Rd := .take r4 (16 * r5.toNat) <| .each (fun i k => .look (r4 + (16 * i).toUInt64) fun s => .look (r4 + (16 * i + 8).toUInt64) fun n =>
    .each (fun j k => .look (s + (16 * j).toUInt64) fun a => .look (s + (16 * j + 8).toUInt64) fun l => .take a l.toNat k) (min 16 n.toNat) k) (min 16 r5.toNat) .stop
  if rust then
    .take r1 80 <| .look r1 fun ma => .look (r1 + 16) fun mn => .look (r1 + 24) fun da => .look (r1 + 40) fun dn => .take ma (34 * mn.toNat) <| .take da dn.toNat <|
      .each (fun i k => let q := r2 + (48 * i).toUInt64
        .take q 48 <| .look q fun key => .look (q + 8) fun lam => .look (q + 16) fun dat => .look (q + 24) fun own => .take key 32 <| .take lam 32 <| .take dat 40 <| .take own 32 k) (min 255 r3.toNat) seeds
  else
    .take r1 40 <| .look r1 fun pid => .look (r1 + 8) fun ma => .look (r1 + 16) fun mn => .look (r1 + 24) fun da => .look (r1 + 32) fun dn => .take pid 32 <| .take da dn.toNat <|
      .each (fun i k => .take (ma + (16 * i).toUInt64) 16 <| .look (ma + (16 * i).toUInt64) fun key => .take key 32 k) (min 255 mn.toNat) <|
      .each (fun i k => let q := r2 + (56 * i).toUInt64
        .take q 56 <| .look q fun key => .look (q + 8) fun lam => .look (q + 32) fun own => .take key 32 <| .take lam 8 <| .take own 32 k) (min 255 r3.toNat) seeds

/-- Memory a call reads or writes. -/
inductive Part where
  /-- `n` bytes at the address in `r`. -/
  | fixed (r : Reg) (n : Nat)
  /-- As many bytes as `len` says. -/
  | upTo (r len : Reg)
  /-- A table of `cnt` addresses, each with a length. -/
  | table (r cnt : Reg)
  /-- The bytes that such a table names. -/
  | slices (r cnt : Reg)
  /-- `n` bytes from this address on. -/
  | place (lo : UInt64) (n : Nat)
  /-- What the runtime reads for a call into another program (`invokeRd`). -/
  | invoke (rust : Bool)
  deriving DecidableEq, Repr

/-- What each system call reads and writes at most (`none`: anything), and how many of `r1` to `r5` it looks at. -/
inductive MemFn where
  | copy | move | set | compare
  deriving DecidableEq, Repr

structure CallSpec where
  reads : UInt32 → Option (List Part)
  writes : UInt32 → Option (List Part)
  args : UInt32 → Nat
  /-- The calls that only move or compare bytes: a graph may do these itself. -/
  direct : UInt32 → Option MemFn := fun _ => none
  /-- Calls that code of a graph takes for calls that may look at anything (`wide`): the host hides the code's own words from them, and has a copy of the accounts. -/
  veil : UInt32 → Bool := fun _ => false

/-- What is promised to the code of a graph. -/
def CallSpec.wide (C : CallSpec) : CallSpec := { C with reads := fun h => if C.veil h then none else C.reads h, veil := fun _ => false }

/-- An address and at most how many bytes, where they are known. -/
def KSt.range (σ : KSt) (a n : Option Vl) : Option (Vl × Nat) :=
  match a, n with
  | some a, some n => (σ.span n).map fun s => (a, s.2)
  | _, _ => none

/-- A part as addresses and numbers of bytes, where they are known. -/
def KSt.part (σ : KSt) : Part → Option (List (Vl × Nat))
  | .fixed r n => (σ.reg r).map fun a => [(a, n)]
  | .upTo r l => (σ.range (σ.reg r) (σ.reg l)).map ([·])
  | .table r l => (σ.range (σ.reg r) (σ.reg l)).map fun s => [(s.1, 16 * s.2)]
  | .slices r l => match σ.reg r, σ.reg l with
    | some a, some (.k n) => if n ≤ 64 then (List.range n.toNat).mapM fun i =>
        σ.range (σ.find (a.plus (16 * i).toUInt64) .b8) (σ.find (a.plus (16 * i + 8).toUInt64) .b8) else none
    | _, _ => none
  | .place lo n => some [(.k lo, n)]
  | .invoke rust => match σ.reg 1, σ.reg 2, σ.reg 3, σ.reg 4, σ.reg 5 with
    | some (.k r1), some (.k r2), some (.k r3), some (.k r4), some (.k r5) =>
      ((invokeRd rust r1 r2 r3 r4 r5).run fun a => match σ.find (.k a) .b8 with | some (.k v) => some v | _ => none).map (·.map fun s => (.k s.1, s.2))
    | _, _, _, _, _ => none

/-- A part, and the table that names it. -/
def Part.all : Part → List Part
  | .slices r l => [.table r l, .slices r l]
  | q => [q]

/-- Nothing the call reads is stale. -/
def KSt.readable (σ : KSt) (ps : Option (List Part)) : Bool :=
  σ.stale.isEmpty || match ps with
    | none => false
    | some ps => (ps.flatMap Part.all).all fun q => match σ.part q with
      | some l => l.all fun s => σ.fresh s.1 s.2
      | none => false

/-- Forget `n` bytes at `a`. `σ`: the state at the call. -/
def KSt.spoil0 (σ τ : KSt) (s : Vl × Nat) : KSt :=
  { τ with cells := τ.cells.filter (fun c => σ.apart c.a c.w.bytes.toNat s.1 s.2), zero := match σ.span s.1 with | some (l, h) => cutRange l (h + s.2) τ.zero | none => [] }

def KSt.spoil0Fast (σ τ : KSt) (s : Vl × Nat) : KSt :=
  match σ.span s.1 with
  | none => { τ with cells := [], zero := [] }
  | some (l, h) =>
    if l < 2 ^ 64 ∧ h < 2 ^ 64 ∧ s.2 < 2 ^ 64 then { τ with cells := clearCells σ.bnds s.1 (.ofNat l) (.ofNat h) (.ofNat s.2) τ.cells, zero := cutRange l (h + s.2) τ.zero } else σ.spoil0 τ s

@[csimp] theorem KSt.spoil0_eq_fast : @KSt.spoil0 = @KSt.spoil0Fast := by
  funext σ τ s
  unfold KSt.spoil0Fast
  split
  · rename_i hs; unfold KSt.spoil0; simp [apart_none hs, hs]
  · rename_i l h hs
    split
    · rename_i hb
      rw [clearCells_eq hs hb.1 hb.2.1, UInt64.toNat_ofNat_of_lt' hb.2.2]
      unfold KSt.spoil0; rw [hs]
    · rfl

/-- Forget one part that the call may write. -/
def KSt.spoil1 (σ τ : KSt) (q : Part) : KSt :=
  match σ.part q with
  | some l => l.foldl σ.spoil0 τ
  | none => { τ with cells := [], zero := [] }

/-- Forget what the call may write. -/
def KSt.spoil (σ : KSt) : Option (List Part) → KSt
  | none => { σ with cells := [], zero := [] }
  | some ps => ps.foldl σ.spoil1 σ

/-- The state after a call: its answer and the units are new variables. -/
def KSt.after (σ : KSt) (C : CallSpec) (h : UInt32) : KSt :=
  let τ := σ.spoil (C.writes h)
  { τ.set 0 (some (.v σ.n 0)) with pc := σ.pc + 1, units := some (.v (σ.n + 1) 0), n := σ.n + 2 }

/-- The program is at the call that ends the tree, with the same operands, and goes on as the target says. -/
def callOk (P : VerifiedProgram) (C : CallSpec) (A : Array KSt) (σ : KSt) (t : GTree) : Bool :=
  match t with
  | .call h regs u j args =>
    decide (σ.pc < P.numSlots) && decide (P.insns[σ.pc]! = some (.callSyscall h)) && regs.size == 5 &&
      (List.range 5).all (fun i => decide (C.args h ≤ i) || σ.regs.getD (i + 1) none == some (regs.getD i (.k 0))) && some u == σ.units.map (·.plus (0 - 1)) && σ.readable (C.reads h) &&
      match A[j]? with
      | some τ => entails (σ.after C h) τ args
      | none => false
  | _ => false

/-- The graph loads a word that the program does not. What is loaded has the width's bound, as with a load of the program (`stepLoad`): whoever follows the
code knows that bound, and a graph that did not would have operations which the code has no use for. -/
def KSt.peek (σ : KSt) (w : MemWidth) (a : Vl) : KSt := ({ σ with n := σ.n + 1, cells := ⟨a, w, .v σ.n 0⟩ :: σ.cells }).bound (.v σ.n 0) 0 (top w)

/-- The graph stores a word of the stack or the heap that the program has stored before. -/
def KSt.owes (L : Lims) (σ : KSt) (w : MemWidth) (a x : Vl) : Bool :=
  (match a with | .k c => L.own c.toNat w.bytes.toNat | .v .. => false) && σ.find a w == some x

def KSt.pay (σ : KSt) (w : MemWidth) (a : Vl) : KSt :=
  match a with
  | .k c => { σ with stale := cutRange c.toNat (c.toNat + w.bytes.toNat) σ.stale }
  | .v .. => σ

/-- Follow the program from `σ` along the tree. The fuel counts instructions and checks. -/
def chk (P : VerifiedProgram) (L : Lims) (C : CallSpec) (A : Array KSt) : Nat → KSt → GTree → Bool
  | 0, _, _ => false
  | n + 1, σ, t =>
    match t with
    | .miss => true
    | t =>
      let arrived := match t with
        | .jump j args => match A[j]? with
          | some τ => entails σ τ args
          | none => false
        | _ => false
      arrived || callOk P C A σ t || match kstep P L σ t with
        | some (.one σ t) => chk P L C A n σ t
        | some (.two σ t τ u) => chk P L C A n σ t && chk P L C A n τ u
        | some .halt => cutExitOk L σ
        | none => match t with
          | .br w32 c a b yes no => a.ok σ.n && b.ok σ.n && chk P L C A n (σ.side w32 c a b true) yes && chk P L C A n (σ.side w32 c a b false) no
          | .op (.load w a) t => a.ok σ.n && σ.fresh a w.bytes.toNat && chk P L C A n (σ.peek w a) t
          | .op (.store w a x) t => σ.owes L w a x && chk P L C A n (σ.pay w a) t
          | _ => false

/-- A value that is known is made of the parameters. -/
def optOk (n : Nat) (x : Option Vl) : Bool := match x with | none => true | some v => v.ok n

def KSt.wf (L : Lims) (τ : KSt) : Bool :=
  τ.stale.all (fun s => decide (s.2 ≤ s.1) || L.own s.1 (s.2 - s.1)) &&
  τ.regs.all (optOk τ.n) && τ.frames.all (fun f => f.ret.ok τ.n && optOk τ.n f.r6 && optOk τ.n f.r7 && optOk τ.n f.r8 && optOk τ.n f.r9) && optOk τ.n τ.units &&
    τ.cells.all (fun c => c.a.ok τ.n && c.x.ok τ.n) && τ.bnds.all (fun b => b.a.ok τ.n)

structure KCert where
  graph : Graph
  states : Array KSt
  /-- For every node, enough instructions. -/
  fuel : Nat

/-- What a program finds in its registers. Its variables: what `r2` holds, and the units. -/
def startRegs : Array (Option Vl) :=
  #[some (.k 0), some (.k 0x400000000), some (.v 0 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0x200001000)]

/-- What is known of a register in the middle of a run: variable `r` is what register `r` holds. -/
def Midway.reg (E : Midway) (r : Nat) : Option Vl := if E.dead.contains r then none else match E.pins.getD r none with
  | some c => some (.k c)
  | none => some (.v r 0)

/-- Number of entry parameters for `Midway`: 11 registers + units + 4 saved registers per suspended frame. -/
def Midway.n (E : Midway) : Nat := 12 + 4 * E.frames.length

/-- What is known of saved register `j ∈ 0..3` (`r6..r9`) in frame `f` whose variable block starts at `base`. -/
def MidwayFrame.reg (f : MidwayFrame) (base j : Nat) : Option Vl :=
  if f.dead.contains j then none
  else match f.pins.getD j none with
  | some c => some (.k c)
  | none => some (.v (base + j) 0)

def MidwayFrame.toKFrame (f : MidwayFrame) (base : Nat) : KFrame :=
  { ret := .k f.ret.toUInt64, r6 := f.reg base 0, r7 := f.reg base 1,
    r8 := f.reg base 2, r9 := f.reg base 3, r10 := f.r10 }

/-- Suspended symbolic call frames at `Midway`, innermost first. -/
def Midway.kframes (E : Midway) : List KFrame :=
  E.frames.mapIdx fun k f => f.toKFrame (12 + 4 * k)

/-- The arguments of the first node at depth 0 (`frames = []`). -/
def Midway.args : Array Vl := #[.v 0 0, .v 1 0, .v 2 0, .v 3 0, .v 4 0, .v 5 0, .v 6 0, .v 7 0, .v 8 0, .v 9 0, .v 10 0, .v 11 0]

/-- The arguments of the first node at arbitrary call depth `E.frames.length`. -/
def Midway.argsOf (E : Midway) : Array Vl := Array.ofFn (n := E.n) fun i => .v i.1 0

def Midway.bare (E : Midway) : KSt :=
  { pc := E.pc, regs := #[E.reg 0, E.reg 1, E.reg 2, E.reg 3, E.reg 4, E.reg 5, E.reg 6, E.reg 7, E.reg 8, E.reg 9, E.reg 10], frames := E.kframes, units := some (.v 11 0), cells := [], stale := [], bnds := [],
    n := E.n, zero := [] }

/-- What the graph knows there. Words that say two things of one address are left out, all of them: no run has both. -/
def Midway.state (E : Midway) : KSt :=
  let σ := { E.bare with cells := E.words.map fun w => ⟨.k w.1, w.2.1, .k w.2.2⟩ }
  if σ.cells.all fun c => σ.find c.a c.w == some c.x then σ else E.bare

/-- What is known where the graph begins. -/
def startSt (P : VerifiedProgram) (L : Lims) : KSt :=
  match L.entry with
  | some E => { E.state with zero := L.facts.map fun f => (f.1, f.1 + f.2.size) }
  | none =>
  { pc := P.entryPc, regs := startRegs, frames := [], units := some (.v 1 0), cells := [], stale := [], bnds := [], n := 2,
    zero := (0x200000000, 0x200000000 + L.stack) :: (0x300000000, 0x300000000 + L.heap) :: L.facts.map fun f => (f.1, f.1 + f.2.size) }

/-- The first node's parameters: how many, and what they are in the variables of the start. -/
def startSize (L : Lims) : Nat := match L.entry with | some E => E.n | none => 2
def startArgs (L : Lims) : Array Vl := match L.entry with | some E => E.argsOf | none => #[.v 0 0, .v 1 0]

/-- **The check.** Node 0 is where the program starts. -/
def certifyKind (P : VerifiedProgram) (L : Lims) (S : CallSpec) (C : KCert) : Bool :=
  !P.cfg.enableStackFrameGaps && C.states.all (fun τ => τ.wf L && τ.units.isSome) && (match C.states[0]? with | some σ => entails (startSt P L) σ (startArgs L) | none => false) &&
  (List.range C.states.size).all fun j => match C.states[j]? with | some σ => chk P L S C.states C.fuel σ (C.graph.nodes.getD j .miss) | none => true

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.findBnd_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.KSt.find_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.KSt.kill_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.dropBnd_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.KSt.around_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.cutRange_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.KSt.spoil0_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.KSt.fresh_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.KSt.learn_eq_fast
#trjitt_verify_axioms Trjitt.Decompile.Kind.KSt.swap_eq_fast
