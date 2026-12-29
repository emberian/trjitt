-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Exec
import Trjitt.Ir.PackedSem

/-!
# A symbolic run of an optimized division helper

`run` follows the packed slots of a 128-bit division wrapper and the helpers it calls, two frames deep,
along the one path that the facts of a domain select. Registers and
stack words are terms over the entry registers. The charge is that of the slots, fused operations
included. Nothing here looks at the raw text or at a table of known programs.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile.Udiv128

/-- The variables of a run: the callee's `r10`, the output pointer, the two operands. The others are
    the entry values of registers that the caller keeps or that nothing reads. -/
abbrev FP : T := .var 0
abbrev OUT : T := .var 1
abbrev N : T := .var 2
abbrev D : T := .var 4

/-- An 8-byte word of the output or of the three frames, which lie one behind the other. -/
inductive Cell where
  | out (i : Nat)
  | frame (i : Nat)
  deriving DecidableEq, Repr

def Cell.apart : Cell → Cell → Bool
  | .out i, .out j | .frame i, .frame j => decide (i + 8 ≤ j ∨ j + 8 ≤ i)
  | _, _ => true

abbrev Cells := List (Cell × T)

def Cells.get (l : Cells) (c : Cell) : Option T := List.lookup c l

/-- Overwrite the word, or add it behind the others where it touches none of them. -/
def Cells.put (c : Cell) (v : T) : Cells → Option Cells
  | [] => some [(c, v)]
  | (x, t) :: l => if x = c then some ((c, v) :: l) else
    if x.apart c then (Cells.put c v l).map ((x, t) :: ·) else none

/-- `a + off` as a word of the output or of the frames. -/
def cellAt (a : T) (off : Int16) : Option Cell :=
  let at' (i : Nat) (c : UInt64) : Option Cell :=
    let n := (c + off16 off + (if i = 0 then 4096 else 0)).toNat
    if i = 0 then if n + 8 ≤ 12288 then some (.frame n) else none
    else if i = 1 then if n = 0 ∨ n = 8 then some (.out n) else none
    else none
  match a with
  | .var i => at' i 0
  | .add 1 (.var i) (.k c) => at' i c
  | _ => none

/-- What a nested call keeps: `r6` to `r10` and where it returns to. -/
structure Saved where
  r6 : T
  r7 : T
  r8 : T
  r9 : T
  r10 : T
  ret : Nat

/-- The eleven registers, flat: a run sets one at nearly every slot. -/
structure File where
  r0 : T
  r1 : T
  r2 : T
  r3 : T
  r4 : T
  r5 : T
  r6 : T
  r7 : T
  r8 : T
  r9 : T
  r10 : T

def File.get (f : File) : Nat → T
  | 0 => f.r0 | 1 => f.r1 | 2 => f.r2 | 3 => f.r3 | 4 => f.r4 | 5 => f.r5
  | 6 => f.r6 | 7 => f.r7 | 8 => f.r8 | 9 => f.r9 | 10 => f.r10 | _ => .k 0

instance : CoeFun File (fun _ => Nat → T) := ⟨File.get⟩

def File.set (f : File) (i : Nat) (x : T) : File := match i with
  | 0 => { f with r0 := x } | 1 => { f with r1 := x } | 2 => { f with r2 := x } | 3 => { f with r3 := x }
  | 4 => { f with r4 := x } | 5 => { f with r5 := x } | 6 => { f with r6 := x } | 7 => { f with r7 := x }
  | 8 => { f with r8 := x } | 9 => { f with r9 := x } | 10 => { f with r10 := x } | _ => f

theorem File.get_set (f : File) (n : Nat) (x : T) (i : Nat) (hi : i < 11) :
    (f.set n x) i = if n = i ∧ n < 11 then x else f i := by
  by_cases hn : n < 11
  · have key : ∀ (n i : Fin 11), (f.set n.val x).get i.val = if n.val = i.val ∧ n.val < 11 then x else f.get i.val := by
      intro n i
      match n, i with
      | ⟨n, hn⟩, ⟨i, hi⟩ =>
        rcases n with _|_|_|_|_|_|_|_|_|_|_|n <;> rcases i with _|_|_|_|_|_|_|_|_|_|_|i <;>
          first | rfl | (exfalso; omega)
    exact key ⟨n, hn⟩ ⟨i, hi⟩
  · rw [show f.set n x = f by unfold File.set; split <;> first | omega | rfl]
    rw [ite_eq_right fun h => hn h.2]

/-- Terms and what they are called from then on: the walk of a long call stays short of terms within terms. -/
abbrev Names := List (T × T)

def tidy (l : Names) (t : T) : T := match t with
  | .k _ | .var _ => t
  | t => (l.lookup t).getD t

structure Cur where
  pc : Nat
  regs : File
  cells : Cells
  /-- The calls that are open, the last one first. -/
  inner : List Saved
  names : Names := []

abbrev setT (f : File) (d : Reg) (x : T) : File := f.set d.toNat x

/-- `x < x` is false. The comparisons of `condT` leave it open. -/
def same : JmpCond → Option Bool
  | .lt | .gt => some false
  | .ge | .le => some true
  | _ => none

def taken (F : Facts) (c : JmpCond) (a b : T) : Option Bool :=
  match condT false F c a b with
  | some (.k v, pol) => some ((v != 0) == pol)
  | _ => if a = b then same c else none

/-- `aluT`, and nothing is left of a small word shifted by half a word. -/
def aluW (F : Facts) (op : AluOp) (a b : T) : Option T :=
  if op = .rsh ∧ b = .k 32 ∧ UB F a < 2 ^ 32 then some (.k 0) else aluT false F op a b

/-- A register the reference machine has. -/
def reg (d : Reg) : Bool := decide (d.toNat < 11)

def Cur.alu (c : Cur) (F : Facts) (op : AluOp) (d : Reg) (b : T) (pc : Nat) : Option Cur :=
  if reg d then (aluW F op (c.regs d.toNat) b).map fun t => { c with pc, regs := setT c.regs d (tidy c.names t) } else none

def Cur.load (c : Cur) (d a : Reg) (off : Int16) : Option Cur :=
  if reg d && reg a then
    ((cellAt (c.regs a.toNat) off).bind c.cells.get).map fun t => { c with pc := c.pc + 1, regs := setT c.regs d t }
  else none

def Cur.store (c : Cur) (d a : Reg) (off : Int16) : Option Cur :=
  if reg d && reg a then
    ((cellAt (c.regs d.toNat) off).bind fun x => Cells.put x (c.regs a.toNat) c.cells).map
      fun l => { c with pc := c.pc + 1, cells := l }
  else none

def Cur.jump (c : Cur) (F : Facts) (j : JmpCond) (a b : T) (off : Int16) : Option Cur :=
  (taken F j a b).map fun t => { c with pc := if t then jumpTargetPc c.pc off else c.pc + 1 }

/-- One slot that is no call and no return: its charge and the state behind it. -/
def next (F : Facts) (c : Cur) : IrOpView → Option (Nat × Cur)
  | .alu64Reg op d a => if reg a then (c.alu F op d (c.regs a.toNat) (c.pc + 1)).map (1, ·) else none
  | .alu64Imm op d x => (c.alu F op d (.k (sext32To64 x)) (c.pc + 1)).map (1, ·)
  | .lddw d x => if reg d then some (1, { c with pc := c.pc + 2, regs := setT c.regs d (.k x) }) else none
  | .ldx .b8 d a o => (c.load d a o).map (1, ·)
  | .fastFrameLoad .b8 d o => (c.load d 10 o).map (1, ·)
  | .stx .b8 d a o => (c.store d a o).map (1, ·)
  | .fastFrameStoreReg .b8 a o => (c.store 10 a o).map (1, ·)
  | .fastWinStoreReg _ .b8 d a o _ => (c.store d a o).map (1, ·)
  | .ja o => some (1, { c with pc := jumpTargetPc c.pc o })
  | .jcc64Imm j d o x => if reg d then (c.jump F j (c.regs d.toNat) (.k (sext32To64 x)) o).map (1, ·) else none
  | .jcc64Reg j d a o => if reg d && reg a then (c.jump F j (c.regs d.toNat) (c.regs a.toNat) o).map (1, ·) else none
  | .macroOp .zextShift64 3 3 3 d a 0 0 32 0 =>
    if reg d && reg a then some (3, { c with pc := c.pc + 3, regs := setT c.regs d (mkLow32 F (c.regs a.toNat)) }) else none
  | .macroOp .zextShift64 2 2 2 d a 0 0 32 0 =>
    if reg d && reg a then some (2, { c with pc := c.pc + 2, regs := setT c.regs d (mkLow32 F (c.regs a.toNat)) }) else none
  | .macroOp .sextShift64 2 2 2 d a 0 0 32 0 =>
    if reg d && reg a then
      ((aluT false F .lsh (c.regs a.toNat) (.k 32)).bind fun x => aluT false F .arsh x (.k 32)).map fun t =>
        (2, { c with pc := c.pc + 2, regs := setT c.regs d t })
    else none
  | .macroOp .boolCset64 3 2 3 d a b 0 tag 0 =>
    if (reg d && reg a) && (reg b && ((tag >>> 8) &&& 1 != 1) && ((tag >>> 16) &&& 1 != 1)) then
      (taken F (jmpCondOfU8 (tag &&& 0xFF).toUInt8) (c.regs a.toNat) (c.regs b.toNat)).map fun t =>
        (if t then 2 else 3, { c with pc := c.pc + 3, regs := setT c.regs d (.k (if t then 1 else 0)) })
    else none
  | .macroOp .leaImm64 2 2 2 d a 0 0 x 0 =>
    if reg d && reg a then
      some (2, { c with pc := c.pc + 2, regs := setT c.regs d (mkAdd (c.regs a.toNat) (.k (sext32To64 (Int32.ofUInt32 x)))) })
    else none
  | .macroOp .csel64 2 1 2 d a x y tag imm =>
    let rhs := ((tag >>> 16) &&& 0xFF).toUInt8
    if (reg d && reg a) && (reg x && reg y) && (reg rhs && ((tag >>> 8) &&& 1 != 1)) then
      (taken F (jmpCondOfU8 (tag &&& 0xFF).toUInt8) (c.regs a.toNat) (c.regs rhs.toNat)).map fun t =>
        (if t then 1 else 2, { c with pc := c.pc + 2, regs := setT c.regs d (if t then c.regs x.toNat else c.regs y.toNat) })
    else none
  | .fusedCmpBranch false imm op j d a o x y =>
    if op ≠ .and ∧ (imm || reg a) = true then
      ((c.alu F op d (if imm then .k (sext32To64 x) else c.regs a.toNat) (c.pc + 1)).bind fun u =>
        u.jump F j (u.regs d.toNat) (.k (sext32To64 y)) o).map (2, ·)
    else if op = .and ∧ (imm && reg d) = true then
      -- a test: the result goes to no register
      ((aluW F .and (c.regs d.toNat) (.k (sext32To64 x))).bind fun t =>
        Cur.jump { c with pc := c.pc + 1 } F j t (.k (sext32To64 y)) o).map (2, ·)
    else none
  | _ => none

/-- Two stores next to each other. Behind a call no window is live, so the slot takes base and offset from its second half. -/
def Cur.pair (c : Cur) (d a b : Reg) (off : Int16) : Option Cur :=
  if -32760 ≤ off.toInt then
    (c.store d a (off - 8)).bind fun u => (u.store d b off).map fun v => { v with pc := c.pc + 2 }
  else none

def pairOf (ir : PackedIrProg) (c : Cur) : IrOpView → Option Cur
  | .macroOp .winStorePair64 2 2 2 _ a b _ _ _ => match ir.getSlot (c.pc + 1) with
    | .fastWinStoreReg _ .b8 d _ off _ => c.pair d a b off
    | _ => none
  | _ => none

/-- `r10` with so many calls open. -/
def top : Nat → T
  | 0 => FP
  | 1 => .add 1 FP (.k 4096)
  | _ => .add 1 FP (.k 8192)

/-- A nested call. Its frame lies directly behind the last one. -/
def Cur.enter (c : Cur) (f : Nat) : Option Cur :=
  if decide (c.inner.length < 2) && decide (c.regs 10 = top c.inner.length) then
    some { c with
      pc := f, regs := setT c.regs 10 (top (c.inner.length + 1))
      inner := ⟨c.regs 6, c.regs 7, c.regs 8, c.regs 9, c.regs 10, c.pc + 1⟩ :: c.inner }
  else none

def Cur.leave (c : Cur) (s : Saved) (l : List Saved) : Cur :=
  { c with
    pc := s.ret, inner := l
    regs := setT (setT (setT (setT (setT c.regs 6 s.r6) 7 s.r7) 8 s.r8) 9 s.r9) 10 s.r10 }

/-- Run to the wrapper's return: all that was charged, that return included, and the last state. -/
def run (ir : PackedIrProg) (F : Facts) : Nat → Cur → Option (Nat × Cur)
  | 0, _ => none
  | fuel + 1, c =>
    if c.pc ≥ ir.numSlots then none else
    match ir.getSlot c.pc with
    | .exit => match c.inner with
      | [] => some (1, c)
      | s :: l => (run ir F fuel (c.leave s l)).map fun x => (x.1 + 1, x.2)
    | .callImm f =>
      if decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty then none else
      match c.enter f.toNat with
      | some u => (run ir F fuel u).map fun x => (x.1 + 1, x.2)
      | none => none
    | op => match next F c op with
      | some (k, u) => (run ir F fuel u).map fun x => (x.1 + k, x.2)
      | none => match pairOf ir c op with
        | some u => (run ir F fuel u).map fun x => (x.1 + 2, x.2)
        | none => none

/-- One slot that is not the wrapper's return. -/
def one (ir : PackedIrProg) (F : Facts) (c : Cur) : Option (Nat × Cur) :=
  if c.pc ≥ ir.numSlots then none else
  match ir.getSlot c.pc with
  | .exit => match c.inner with
    | [] => none
    | s :: l => some (1, c.leave s l)
  | .callImm f =>
    if decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty then none else (c.enter f.toNat).map (1, ·)
  | op => match next F c op with
    | some x => some x
    | none => (pairOf ir c op).map (2, ·)

/-- As far as the facts reach: what was charged and the state there. -/
def pre (ir : PackedIrProg) (F : Facts) : Nat → Nat → Cur → Nat × Cur
  | 0, k, c => (k, c)
  | fuel + 1, k, c => match one ir F c with
    | some (j, u) => pre ir F fuel (k + j) u
    | none => (k, c)

/-- The state at entry when the upper words of both operands are zero. -/
def start (byReg : Bool) (f : Nat) : Cur where
  pc := f
  regs :=
    { r0 := .var 10
      r1 := if byReg then N else OUT
      r2 := if byReg then .k 0 else N
      r3 := if byReg then D else .k 0
      r4 := if byReg then .k 0 else D
      r5 := if byReg then .var 11 else .k 0
      r6 := .var 6, r7 := .var 7, r8 := .var 8, r9 := .var 9, r10 := FP }
  cells := []
  inner := []

/-- The leading zeros of a double word whose upper word is zero. -/
def zeros (a : T) : T := .add 1 (.app1 .clz a) (.k 64)

/-- `d ≠ 0` and `2 d ≤ n`. -/
def half : Facts :=
  [(.app1 .eqz N, false), (.app1 .eqz D, false), (.app2 .ltu N D, false),
   (.app2 .ltu (zeros N) (zeros D), true), (.app2 .ltu (zeros D) (zeros N), false)]

/-! ## Pre-Indexed Unboxed `Facts` & Tail-Recursive `@[csimp]` Walk (`0` per-step `mkSub` or bignums) -/

section FastWalk

structure PrepFacts where
  raw     : Facts
  ubAtoms : List (T × UInt64)
  lbAtoms : List (T × Nat)
  ubDiffs : List (T × UInt64)
  lbDiffs : List T

private def topNat : Nat := 2 ^ 64 - 1

@[inline] private def u64ToNat (u : UInt64) : Nat :=
  if u == 0xFFFFFFFFFFFFFFFF then topNat else u.toNat

private theorem u64ToNat_eq (u : UInt64) : u64ToNat u = u.toNat := by
  unfold u64ToNat
  by_cases h : u = 0xFFFFFFFFFFFFFFFF
  · subst h; decide
  · simp [h]

private theorem u64_sub1_toNat (c : UInt64) : (if c == 0 then 0 else c - 1).toNat = c.toNat - 1 := by
  by_cases h : c = 0
  · subst h; rfl
  · have hb : (c == 0) = false := beq_eq_false_iff_ne.mpr h
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have h1 : (1 : UInt64) ≤ c := UInt64.le_iff_toNat_le.mpr (Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp hz))
    exact UInt64.toNat_sub_of_le c 1 h1

private theorem u64_mask_clz_toNat (c : UInt64) (hc : c.toNat < 64) :
    (((1 : UInt64) <<< (63 - c)) - 1).toNat = 2 ^ (63 - c.toNat) - 1 := by
  have hle : c ≤ 63 := UInt64.le_iff_toNat_le.mpr (by change c.toNat ≤ 63; omega)
  have hsub : (63 - c).toNat = 63 - c.toNat := UInt64.toNat_sub_of_le 63 c hle
  have hsh : ((1 : UInt64) <<< (63 - c)).toNat = 2 ^ (63 - c.toNat) := by
    rw [UInt64.toNat_shiftLeft, hsub, Nat.mod_eq_of_lt (by omega : 63 - c.toNat < 64),
        Nat.shiftLeft_eq]
    change 1 * 2 ^ (63 - c.toNat) % 2 ^ 64 = 2 ^ (63 - c.toNat)
    rw [Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 63 - c.toNat < 64))
  have hpos : (1 : UInt64) ≤ ((1 : UInt64) <<< (63 - c)) := by
    rw [UInt64.le_iff_toNat_le, hsh]; exact Nat.one_le_two_pow
  rw [UInt64.toNat_sub_of_le _ 1 hpos, hsh]; rfl

private def extractUbAtom : T × Bool → Option (T × UInt64)
  | (.app .ltu a b _ _, pol) =>
    if pol then
      match b, a with
      | .k c, _ => some (a, if c == 0 then 0 else c - 1)
      | .app .clz x _ _ _, .k c => if c.toNat < 64 then some (x, ((1 : UInt64) <<< (63 - c)) - 1) else none
      | _, _ => none
    else
      match a with
      | .k c => some (b, c)
      | _ => none
  | (.app .eqz a _ _ _, false) => some (.app1 .clz a, 63)
  | _ => none

private theorem extractUbAtom_spec (t : T) (f : T × Bool) (acc : UInt64) :
    (match extractUbAtom f with
      | some (x, u) => if x == t && u < acc then u else acc
      | none => acc).toNat = min acc.toNat (ubFact t f) := by
  have hmax : acc.toNat ≤ 2 ^ 64 - 1 := by have := acc.toNat_lt; omega
  have hmin_eq (u : UInt64) : (if u < acc then u else acc).toNat = min acc.toNat u.toNat := by
    by_cases hlt : u < acc
    · rw [ite_eq_left hlt]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · rw [ite_eq_right hlt]; have : ¬ (u.toNat < acc.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega
  suffices h : ubFact t f =
      match extractUbAtom f with
      | some (x, u) => if x = t then u.toNat else 2 ^ 64 - 1
      | none => 2 ^ 64 - 1 by
    rw [h]
    cases he : extractUbAtom f with
    | none => exact (Nat.min_eq_left hmax).symm
    | some p =>
      rcases p with ⟨x, u⟩
      by_cases hxt : x = t
      · subst hxt; simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, ↓reduceIte, hmin_eq]
      · have hne : (x == t) = false := beq_eq_false_iff_ne.mpr hxt
        simp only [hne, hxt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
  unfold ubFact
  split
  · rename_i a cv c1 d1
    rw [show extractUbAtom (.app .ltu a (.k cv) c1 d1, true) = some (a, if cv == 0 then 0 else cv - 1) from rfl]
    dsimp only
    rw [u64_sub1_toNat]
  · rfl
  · rename_i cv a b2 c2 d2 c1 d1
    by_cases hlt64 : cv.toNat < 64
    · have hex : extractUbAtom (.app .ltu (.k cv) (.app .clz a b2 c2 d2) c1 d1, true) =
          some (a, ((1 : UInt64) <<< (63 - cv)) - 1) := by
        unfold extractUbAtom; simp only [hlt64, ↓reduceIte]
      rw [hex]; simp only [hlt64, and_true, u64_mask_clz_toNat cv hlt64]
    · have hex : extractUbAtom (.app .ltu (.k cv) (.app .clz a b2 c2 d2) c1 d1, true) = none := by
        unfold extractUbAtom; simp only [hlt64, ↓reduceIte]
      rw [hex]; simp only [hlt64, and_false, ↓reduceIte]
  · rename_i a b1 c1 d1
    rw [show extractUbAtom (.app .eqz a b1 c1 d1, false) = some (.app1 .clz a, 63) from rfl]
    by_cases hat : T.app1 .clz a = t
    · subst hat; rfl
    · have hne' : ¬ (t = T.app1 .clz a) := fun h => hat h.symm
      simp only [hat, hne', ↓reduceIte]
  · rename_i _ h1 h2 h3 h4
    have hex : extractUbAtom f = none := by
      rcases f with ⟨tm, pol⟩
      cases tm with
      | k _ | var _ | add _ _ _ => cases pol <;> rfl
      | app fn a b c d =>
        cases fn <;> try (cases pol <;> rfl)
        · cases pol
          · cases a with
            | k cv => exact False.elim (h2 _ _ _ _ rfl)
            | _ => rfl
          · cases b with
            | k cv => exact False.elim (h1 _ _ _ _ rfl)
            | app fn2 a2 b2 c2 d2 =>
              cases fn2 <;> try rfl
              cases a with
              | k cv => exact False.elim (h3 _ _ _ _ _ _ _ rfl)
              | _ => rfl
            | _ => rfl
        · cases pol
          · exact False.elim (h4 _ _ _ _ rfl)
          · rfl
    rw [hex]

private def foldUbPairs (t : T) (acc : UInt64) : List (T × UInt64) → UInt64
  | [] => acc
  | (x, u) :: xs => foldUbPairs t (if x == t && u < acc then u else acc) xs

private theorem foldUbPairs_filterMap {α : Type} (g : α → Option (T × UInt64)) (t : T)
    (xs : List α) (acc : UInt64) :
    foldUbPairs t acc (xs.filterMap g) =
      xs.foldl (fun a e => match g e with | some (x, u) => if x == t && u < a then u else a | none => a) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons e xs ih =>
    dsimp only [List.filterMap, List.foldl]
    cases g e with
    | none => exact ih acc
    | some p => rcases p with ⟨x, u⟩; exact ih _

private theorem ubFacts_eq_u64 (F : Facts) (t : T) :
    (foldUbPairs t 0xFFFFFFFFFFFFFFFF (F.filterMap extractUbAtom)).toNat = ubFacts F t := by
  rw [foldUbPairs_filterMap]
  unfold ubFacts
  have h0 : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  rw [← h0]
  generalize (0xFFFFFFFFFFFFFFFF : UInt64) = acc
  induction F generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    dsimp only [List.foldl]
    rw [ih, extractUbAtom_spec]

private theorem top_le_max (i : Int × Int) : Trjitt.Decompile.Udiv128.top i ≤ 2 ^ 64 - 1 := by
  unfold Trjitt.Decompile.Udiv128.top
  split <;> omega

private theorem ub_le_max (F : Facts) (t : T) : ub F t ≤ 2 ^ 64 - 1 := by
  unfold ub
  split
  · rename_i c; have := c.toNat_lt; omega
  · exact top_le_max _

private theorem u64_ofNat_ub (F : Facts) (t : T) : (UInt64.ofNat (ub F t)).toNat = ub F t := by
  have h := ub_le_max F t
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show ub F t < 2 ^ 64 by omega)]

private def extractLbAtom : T × Bool → Option (T × Nat)
  | (.app .ltu a b _ _, pol) =>
    if pol then
      match a with | .k c => some (b, c.toNat + 1) | _ => none
    else
      match b with | .k c => some (a, c.toNat) | _ => none
  | _ => none

private def foldLbPairs (t : T) (acc : Nat) : List (T × Nat) → Nat
  | [] => acc
  | (x, v) :: xs => foldLbPairs t (if x == t && acc < v then v else acc) xs

private theorem extractLbAtom_spec (t : T) (f : T × Bool) (acc : Nat) :
    (match extractLbAtom f with
      | some (x, v) => if x == t && acc < v then v else acc
      | none => acc) = max acc (lbFact t f) := by
  have hmax_eq (v : Nat) : (if acc < v then v else acc) = max acc v := by
    by_cases hlt : acc < v
    · rw [ite_eq_left hlt]; omega
    · rw [ite_eq_right hlt]; omega
  suffices h : lbFact t f =
      match extractLbAtom f with
      | some (x, v) => if x = t then v else 0
      | none => 0 by
    rw [h]
    cases he : extractLbAtom f with
    | none => dsimp only; omega
    | some p =>
      rcases p with ⟨x, v⟩
      by_cases hxt : x = t
      · subst hxt; simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, ↓reduceIte, hmax_eq]
      · have hne : (x == t) = false := beq_eq_false_iff_ne.mpr hxt
        simp only [hne, hxt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
  unfold lbFact
  split
  · rfl
  · rfl
  · rename_i _ h1 h2
    have hex : extractLbAtom f = none := by
      rcases f with ⟨tm, pol⟩
      cases tm with
      | k _ | var _ | add _ _ _ => rfl
      | app fn a b c d =>
        cases fn <;> try rfl
        cases pol
        · cases b with
          | k cv => exact False.elim (h2 _ _ _ _ rfl)
          | _ => rfl
        · cases a with
          | k cv => exact False.elim (h1 _ _ _ _ rfl)
          | _ => rfl
    rw [hex]

private theorem lbFacts_eq_fast (F : Facts) (t : T) :
    foldLbPairs t 0 (F.filterMap extractLbAtom) = lbFacts F t := by
  have hfm : ∀ (xs : Facts) (acc : Nat),
      foldLbPairs t acc (xs.filterMap extractLbAtom) =
        xs.foldl (fun a e => match extractLbAtom e with | some (x, v) => if x == t && a < v then v else a | none => a) acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons e xs ih =>
      intro acc; dsimp only [List.filterMap, List.foldl]
      cases extractLbAtom e with
      | none => exact ih acc
      | some p => rcases p with ⟨x, v⟩; exact ih _
  rw [hfm]
  unfold lbFacts
  generalize (0 : Nat) = acc
  induction F generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    dsimp only [List.foldl]
    rw [ih, extractLbAtom_spec]

private def ivP (ubA : List (T × UInt64)) (lbA : List (T × Nat)) : T → Int × Int
  | .k c => (sgn c, sgn c)
  | .var i => (foldLbPairs (.var i) 0 lbA, u64ToNat (foldUbPairs (.var i) 0xFFFFFFFFFFFFFFFF ubA))
  | .add c a r =>
    let x := ivP ubA lbA a
    let y := ivP ubA lbA r
    if 0 ≤ sgn c then (sgn c * x.1 + y.1, sgn c * x.2 + y.2) else (sgn c * x.2 + y.1, sgn c * x.1 + y.2)
  | .app f a b c d =>
    let u := Trjitt.Decompile.Udiv128.top (ivP ubA lbA a)
    let t0 := T.app f a b c d
    (foldLbPairs t0 0 lbA, (min (u64ToNat (foldUbPairs t0 0xFFFFFFFFFFFFFFFF ubA)) (match f, b with
      | .clz, _ => 64
      | .low32, _ => min (2 ^ 32 - 1) u
      | .ltu, _ => 1
      | .eqz, _ => 1
      | .divu, _ => u
      | .shr, .k s => u / 2 ^ (s.toNat % 64)
      | .and, .k m => m.toNat
      | _, _ => 2 ^ 64 - 1) : Nat))

private theorem ivP_eq (F : Facts) (t : T) :
    ivP (F.filterMap extractUbAtom) (F.filterMap extractLbAtom) t = iv F t := by
  induction t with
  | k c => rfl
  | var i => simp only [ivP, iv, u64ToNat_eq, ubFacts_eq_u64, lbFacts_eq_fast]
  | add c a r iha ihr => simp only [ivP, iv, iha, ihr]
  | app f a b c d iha _ _ _ =>
    simp only [ivP, iv, iha, u64ToNat_eq, ubFacts_eq_u64, lbFacts_eq_fast]
    cases f <;> cases b <;> rfl

@[inline] private def ubP (ubA : List (T × UInt64)) (lbA : List (T × Nat)) : T → UInt64
  | .k c => c
  | t =>
    let i := ivP ubA lbA t
    if 0 ≤ i.1 ∧ i.2 < 2 ^ 64 then UInt64.ofNat i.2.toNat else 0xFFFFFFFFFFFFFFFF

private theorem ubP_toNat (F : Facts) (t : T) :
    (ubP (F.filterMap extractUbAtom) (F.filterMap extractLbAtom) t).toNat = ub F t := by
  cases t with
  | k c => rfl
  | _ =>
    unfold ubP ub Trjitt.Decompile.Udiv128.top
    dsimp only
    rw [ivP_eq]
    split
    · rename_i h
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · rfl

@[inline] private def lbP (ubA : List (T × UInt64)) (lbA : List (T × Nat)) : T → Nat
  | .k c => c.toNat
  | t =>
    let i := ivP ubA lbA t
    if 0 ≤ i.1 ∧ i.2 < 2 ^ 64 then i.1.toNat else 0

private theorem lbP_eq (F : Facts) (t : T) :
    lbP (F.filterMap extractUbAtom) (F.filterMap extractLbAtom) t = lb F t := by
  cases t <;> simp [lbP, lb, ivP_eq]

private def extractUbDiff (ubA : List (T × UInt64)) (lbA : List (T × Nat)) : T × Bool → Option (T × UInt64)
  | (.app .ltu a b _ _, true)  => some (mkSub b a, ubP ubA lbA b)
  | (.app .ltu a b _ _, false) => some (mkSub a b, ubP ubA lbA a)
  | _ => none

private def extractLbDiff : T × Bool → Option T
  | (.app .ltu a b _ _, true) => some (mkSub b a)
  | _ => none

def prepFacts (F : Facts) : PrepFacts :=
  let ubA := F.filterMap extractUbAtom
  let lbA := F.filterMap extractLbAtom
  { raw := F
    ubAtoms := ubA
    lbAtoms := lbA
    ubDiffs := F.filterMap (extractUbDiff ubA lbA)
    lbDiffs := F.filterMap extractLbDiff }

@[inline] private def UBP (P : PrepFacts) (t : T) : UInt64 :=
  let u0 := ubP P.ubAtoms P.lbAtoms t
  let u1 := foldUbPairs t u0 P.ubAtoms
  foldUbPairs t u1 P.ubDiffs

@[inline] private def LBP (P : PrepFacts) (t : T) : Nat :=
  let l0 := lbP P.ubAtoms P.lbAtoms t
  let l1 := foldLbPairs t l0 P.lbAtoms
  if l1 == 0 && P.lbDiffs.any (· == t) then 1 else l1

private theorem extractUbDiff_spec (F : Facts) (t : T) (f : T × Bool) (acc : UInt64) :
    (match extractUbDiff (F.filterMap extractUbAtom) (F.filterMap extractLbAtom) f with
      | some (d, u) => if d == t && u < acc then u else acc
      | none => acc).toNat = min acc.toNat (ubDiff F t f) := by
  have hmax : acc.toNat ≤ 2 ^ 64 - 1 := by have := acc.toNat_lt; omega
  have hmin_eq (u : UInt64) : (if u < acc then u else acc).toNat = min acc.toNat u.toNat := by
    by_cases hlt : u < acc
    · rw [ite_eq_left hlt]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · rw [ite_eq_right hlt]; have : ¬ (u.toNat < acc.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega
  rcases f with ⟨tm, pol⟩
  cases tm with
  | k _ | var _ | add _ _ _ =>
    cases pol <;> (dsimp only [extractUbDiff, ubDiff]; omega)
  | app fn a b c d =>
    cases fn <;> cases pol <;> try (dsimp only [extractUbDiff, ubDiff]; omega)
    · -- ltu, false
      dsimp only [extractUbDiff, ubDiff]
      by_cases heq : mkSub a b = t
      · subst heq; simp [hmin_eq, ubP_toNat]
      · have hne : (mkSub a b == t) = false := beq_eq_false_iff_ne.mpr heq
        simp only [hne, heq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
    · -- ltu, true
      dsimp only [extractUbDiff, ubDiff]
      by_cases heq : mkSub b a = t
      · subst heq; simp [hmin_eq, ubP_toNat]
      · have hne : (mkSub b a == t) = false := beq_eq_false_iff_ne.mpr heq
        simp only [hne, heq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega

private theorem UBP_toNat (F : Facts) (t : T) : (UBP (prepFacts F) t).toNat = UB F t := by
  unfold UBP prepFacts UB
  dsimp only
  rw [foldUbPairs_filterMap, foldUbPairs_filterMap]
  have h1 : ∀ (xs : Facts) (a0 : UInt64),
      (xs.foldl (fun a e => match extractUbAtom e with | some (x, u) => if x == t && u < a then u else a | none => a) a0).toNat =
        xs.foldl (fun n f => min n (ubFact t f)) a0.toNat := by
    intro xs; induction xs with
    | nil => intro a0; rfl
    | cons f fs ih => intro a0; dsimp only [List.foldl]; rw [ih, extractUbAtom_spec]
  have h2 : ∀ (xs : Facts) (a0 : UInt64),
      (xs.foldl (fun a e => match extractUbDiff (F.filterMap extractUbAtom) (F.filterMap extractLbAtom) e with
        | some (x, u) => if x == t && u < a then u else a | none => a) a0).toNat =
        xs.foldl (fun n f => min n (ubDiff F t f)) a0.toNat := by
    intro xs; induction xs with
    | nil => intro a0; rfl
    | cons f fs ih => intro a0; dsimp only [List.foldl]; rw [ih, extractUbDiff_spec]
  rw [h2, h1, ubP_toNat]
  -- Both foldls compute min over commutative/associative `Nat.min`!
  have hcomm : ∀ (xs : Facts) (m : Nat),
      xs.foldl (fun n f => min n (ubDiff F t f)) (xs.foldl (fun n f => min n (ubFact t f)) m) =
        xs.foldl (fun n f => min n (min (ubFact t f) (ubDiff F t f))) m := by
    have hpull : ∀ (ys : Facts) (m k : Nat),
        ys.foldl (fun n f => min n (ubFact t f)) (min m k) =
          min (ys.foldl (fun n f => min n (ubFact t f)) m) k := by
      intro ys; induction ys with
      | nil => intro m k; rfl
      | cons y ys ih =>
        intro m k; dsimp only [List.foldl]; rw [← ih]
        congr 1; omega
    have hpull2 : ∀ (ys : Facts) (m k : Nat),
        ys.foldl (fun n f => min n (ubDiff F t f)) (min m k) =
          min (ys.foldl (fun n f => min n (ubDiff F t f)) m) k := by
      intro ys; induction ys with
      | nil => intro m k; rfl
      | cons y ys ih =>
        intro m k; dsimp only [List.foldl]; rw [← ih]
        congr 1; omega
    have hpullBoth : ∀ (ys : Facts) (m k : Nat),
        ys.foldl (fun n f => min n (min (ubFact t f) (ubDiff F t f))) (min m k) =
          min (ys.foldl (fun n f => min n (min (ubFact t f) (ubDiff F t f))) m) k := by
      intro ys; induction ys with
      | nil => intro m k; rfl
      | cons y ys ih =>
        intro m k; dsimp only [List.foldl]; rw [← ih]
        congr 1; omega
    intro xs; induction xs with
    | nil => intro m; rfl
    | cons x xs ih =>
      intro m; dsimp only [List.foldl]
      rw [hpull2, hpull, hpull2, ih m, hpullBoth]
      omega
  exact hcomm F (ub F t)

private theorem LBP_eq (F : Facts) (t : T) : LBP (prepFacts F) t = LB F t := by
  unfold LBP prepFacts LB
  dsimp only
  have hfm : ∀ (xs : Facts) (acc : Nat),
      foldLbPairs t acc (xs.filterMap extractLbAtom) =
        xs.foldl (fun n f => max n (lbFact t f)) acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons f fs ih =>
      intro acc; dsimp only [List.filterMap, List.foldl]
      cases h : extractLbAtom f with
      | none =>
        have : max acc (lbFact t f) = acc := by rw [← extractLbAtom_spec, h]
        rw [this]; exact ih acc
      | some p =>
        rcases p with ⟨x, v⟩
        have : max acc (lbFact t f) = (if x == t && acc < v then v else acc) := by
          rw [← extractLbAtom_spec, h]
        rw [this]; exact ih _
  rw [hfm, lbP_eq]
  have hany : ∀ (xs : Facts),
      (xs.filterMap extractLbDiff).any (· == t) = xs.any (fun f => lbDiff t f == 1) := by
    intro xs; induction xs with
    | nil => rfl
    | cons f fs ih =>
      rcases f with ⟨tm, pol⟩
      cases tm with
      | k _ | var _ | add _ _ _ => cases pol <;> exact ih
      | app fn a b c d =>
        cases fn <;> cases pol <;> try exact ih
        by_cases he : mkSub b a = t
        · subst he
          have h1 : lbDiff (mkSub b a) (.app .ltu a b c d, true) = 1 := by simp [lbDiff]
          dsimp only [List.filterMap, extractLbDiff, List.any]
          rw [h1, beq_self_eq_true]; rfl
        · have hne : (mkSub b a == t) = false := beq_eq_false_iff_ne.mpr he
          have h0 : lbDiff t (.app .ltu a b c d, true) = 0 := by simp [lbDiff, he]
          dsimp only [List.filterMap, extractLbDiff, List.any]
          rw [hne, h0]; exact ih
  rw [hany]
  have hfold : ∀ (xs : Facts) (m : Nat),
      (let l1 := xs.foldl (fun n f => max n (lbFact t f)) m
       if l1 == 0 && xs.any (fun f => lbDiff t f == 1) then 1 else l1) =
        xs.foldl (fun n f => max n (max (lbFact t f) (lbDiff t f))) m := by
    have hpull : ∀ (ys : Facts) (m k : Nat),
        ys.foldl (fun n f => max n (max (lbFact t f) (lbDiff t f))) (max m k) =
          max (ys.foldl (fun n f => max n (max (lbFact t f) (lbDiff t f))) m) k := by
      intro ys; induction ys with
      | nil => intro m k; rfl
      | cons y ys ih => intro m k; dsimp only [List.foldl]; rw [← ih]; congr 1; omega
    have hpull1 : ∀ (ys : Facts) (m k : Nat),
        ys.foldl (fun n f => max n (lbFact t f)) (max m k) =
          max (ys.foldl (fun n f => max n (lbFact t f)) m) k := by
      intro ys; induction ys with
      | nil => intro m k; rfl
      | cons y ys ih => intro m k; dsimp only [List.foldl]; rw [← ih]; congr 1; omega
    have hbd : ∀ f : T × Bool, lbDiff t f = 0 ∨ lbDiff t f = 1 := by
      rintro ⟨tm, pol⟩
      cases tm with
      | k _ | var _ | add _ _ _ => cases pol <;> exact .inl rfl
      | app fn a b c d =>
        cases fn <;> cases pol <;> try exact .inl rfl
        dsimp only [lbDiff]
        split
        · exact .inr rfl
        · exact .inl rfl
    have hstep (L K D : Nat) (A : Bool) (hD : D = 0 ∨ D = 1) :
        (if (max L K == 0 && (D == 1 || A)) = true then 1 else max L K) =
          max (if (L == 0 && A) = true then 1 else L) (max K D) := by
      have hsucc (a b : Nat) : (max (a + 1) b == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hsucc2 (a b : Nat) : (max a (b + 1) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hsz (a : Nat) : (a + 1 == 0) = false := rfl
      have hz0 : ((0 : Nat) == 0) = true := rfl
      have hd0 : ((0 : Nat) == 1) = false := rfl
      have hd1 : ((1 : Nat) == 1) = true := rfl
      rcases hD with rfl | rfl <;> cases A <;> cases L <;> cases K
      all_goals (
        try simp only [hsucc, hsucc2, hsz, hz0, hd0, hd1,
          Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
          Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        first | rfl | omega)
    intro xs; induction xs with
    | nil => intro m; simp only [List.foldl, List.any, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    | cons x xs ih =>
      intro m; simp only [List.foldl, List.any]
      rw [hpull xs m (max (lbFact t x) (lbDiff t x)), ← ih m]
      dsimp only
      simp only [hpull1 xs m (lbFact t x)]
      exact hstep _ _ _ _ (hbd x)
  exact hfold F (lb F t)

private def mkLow32P (P : PrepFacts) (a : T) : T :=
  match a with
  | .k c => .k (c &&& 0xFFFFFFFF)
  | .app .low32 _ _ _ _ => a
  | _ => if UBP P a < 0x100000000 then a else .app1 .low32 a

private theorem mkLow32P_eq (F : Facts) (a : T) : mkLow32P (prepFacts F) a = mkLow32 F a := by
  have h : (UBP (prepFacts F) a < 0x100000000) ↔ (UB F a < 2 ^ 32) := by
    rw [UInt64.lt_iff_toNat_lt, UBP_toNat]; rfl
  unfold mkLow32P mkLow32
  cases a with
  | k _ => rfl
  | var _ | add _ _ _ => dsimp only; simp only [h]
  | app fn _ _ _ _ => cases fn <;> dsimp only <;> simp only [h]

private def mkShrP (P : PrepFacts) (a s : T) : T :=
  match s with
  | .k c =>
    match a with
    | .k x => .k (x >>> (c &&& 63))
    | _ =>
      if c = 32 then match div32 a with
        | some b => mkLow32P P b
        | none => .app2 .shr a (.k c)
      else if c = 56 then (mkClz a).getD (.app2 .shr a (.k c))
      else .app2 .shr a (.k c)
  | s => .app2 .shr a (Trjitt.Decompile.Udiv128.count s)

private theorem mkShrP_eq (F : Facts) (a s : T) : mkShrP (prepFacts F) a s = mkShr F a s := by
  unfold mkShrP mkShr
  cases s <;> try rfl
  cases a <;> try rfl
  all_goals (dsimp only; cases div32 _ <;> simp only [mkLow32P_eq])

private def mkSarP (P : PrepFacts) (a s : T) : Option T :=
  if s = .k 32 then (div32 a).map fun b => if UBP P b < 0x80000000 then b else .app1 .sext32 b else none

private theorem mkSarP_eq (F : Facts) (a s : T) : mkSarP (prepFacts F) a s = mkSar F a s := by
  unfold mkSarP mkSar
  have h (b : T) : (UBP (prepFacts F) b < 0x80000000) ↔ (UB F b < 2 ^ 31) := by
    rw [UInt64.lt_iff_toNat_lt, UBP_toNat]; rfl
  split <;> simp [h]

private def mkOrP (P : PrepFacts) (a b : T) : T :=
  match a, b with
  | .k x, .k y => .k (x ||| y)
  | a, b =>
    if a = .k 0 then b else if b = .k 0 then a else
    match (smearStep a b).orElse fun _ => smearStep b a with
    | some t => t
    | none =>
      if (div32 a).isSome ∧ UBP P b < 0x100000000 then mkAdd a b
      else if (div32 b).isSome ∧ UBP P a < 0x100000000 then mkAdd a b
      else comm .or a b

private theorem mkOrP_eq (F : Facts) (a b : T) : mkOrP (prepFacts F) a b = mkOr F a b := by
  have hb : (UBP (prepFacts F) b < 0x100000000) ↔ (UB F b < 2 ^ 32) := by
    rw [UInt64.lt_iff_toNat_lt, UBP_toNat]; rfl
  have ha : (UBP (prepFacts F) a < 0x100000000) ↔ (UB F a < 2 ^ 32) := by
    rw [UInt64.lt_iff_toNat_lt, UBP_toNat]; rfl
  unfold mkOrP mkOr
  cases a <;> cases b <;> try rfl
  all_goals (dsimp only; cases ((smearStep _ _).orElse fun _ => smearStep _ _) <;> dsimp only <;> simp only [ha, hb])

private def mkAndKP (P : PrepFacts) (a : T) (m : UInt64) : T :=
  match a with
  | .k x => .k (x &&& m)
  | a =>
    if m = 0xFFFFFFFF then mkLow32P P a
    else if m = 127 ∧ UBP P a < 128 then a
    else if m = m3 then (pop3Step a).getD (.app2 .and a (.k m))
    else .app2 .and a (.k m)

private def mkAndP (P : PrepFacts) (a b : T) : T :=
  match b with
  | .k m => mkAndKP P a m
  | b => match a with
    | .k m => mkAndKP P b m
    | a => comm .and a b

private theorem mkAndP_eq (F : Facts) (a b : T) : mkAndP (prepFacts F) a b = mkAnd F a b := by
  have h128 (x : T) : (UBP (prepFacts F) x < 128) ↔ (UB F x < 128) := by
    rw [UInt64.lt_iff_toNat_lt, UBP_toNat]; rfl
  cases b <;> cases a <;> simp [mkAndP, mkAnd, mkAndKP, mkAndK, mkLow32P_eq, h128]

private def mkEqzP (P : PrepFacts) (a : T) : T :=
  if a = .k 0 then .k 1
  else if 1 ≤ LBP P a ∨ 1 ≤ LBP P (mkNeg a) then .k 0
  else match look P.raw (.app1 .eqz a) with
    | some b => flag b
    | none => match look P.raw (.app1 .eqz (mkNeg a)) with
      | some b => flag b
      | none => .app1 .eqz a

private theorem mkEqzP_eq (F : Facts) (a : T) : mkEqzP (prepFacts F) a = mkEqz F a := by
  unfold mkEqzP mkEqz
  rw [LBP_eq, LBP_eq]; rfl

private def ltuLookP (P : PrepFacts) (a b : T) : T :=
  match look P.raw (.app2 .ltu a b) with
  | some r => flag r
  | none =>
    if b = .k 1 then mkEqzP P a
    else if look P.raw (.app1 .eqz (mkSub a b)) = some true ∨ look P.raw (.app1 .eqz (mkSub b a)) = some true then .k 0
    else .app2 .ltu a b

private def ltuShiftP (P : PrepFacts) (a b : T) : T :=
  match a, b with
  | .k c, b =>
    if constL b ≤ c ∧ (constL b).toNat ≤ lbP P.ubAtoms P.lbAtoms b then ltuLookP P (.k (c - constL b)) (dropL b) else ltuLookP P (.k c) b
  | a, .k c =>
    if constL a ≤ c ∧ (constL a).toNat ≤ lbP P.ubAtoms P.lbAtoms a then ltuLookP P (dropL a) (.k (c - constL a)) else ltuLookP P a (.k c)
  | a, b => ltuLookP P a b

private def mkLtuP (P : PrepFacts) (a b : T) : T :=
  if u64ToNat (UBP P a) < LBP P b then .k 1
  else if u64ToNat (UBP P b) ≤ LBP P a then .k 0
  else match ltuShiftP P a b, ltuLookP P a (mkSub a b) with
    | .k c, _ => .k c
    | _, .k c => .k c
    | r, _ => r

private theorem mkLtuP_eq (F : Facts) (a b : T) : mkLtuP (prepFacts F) a b = mkLtu F a b := by
  have hl : ∀ x y, ltuLookP (prepFacts F) x y = ltuLook F x y := fun x y => by
    unfold ltuLookP ltuLook; rw [mkEqzP_eq]; rfl
  have hlbP : ∀ x, lbP (prepFacts F).ubAtoms (prepFacts F).lbAtoms x = lb F x := lbP_eq F
  have hs : ltuShiftP (prepFacts F) a b = ltuShift F a b := by
    cases a <;> cases b <;> simp [ltuShiftP, ltuShift, hlbP, hl]
  unfold mkLtuP mkLtu
  rw [u64ToNat_eq, u64ToNat_eq, UBP_toNat, UBP_toNat, LBP_eq, LBP_eq, hs, hl]
  cases ltuShift F a b <;> cases ltuLook F a (mkSub a b) <;> rfl

private def aluT0P (P : PrepFacts) (op : AluOp) (a b : T) : Option T :=
  match op with
  | .add => some (mkAdd a b)
  | .sub => some (mkSub a b)
  | .mul => some (mkMul a b)
  | .div => if mkEqzP P b = .k 0 then some (mkDiv a b) else none
  | .mod => if mkEqzP P b = .k 0 then some (mkMod a b) else none
  | .or => some (mkOrP P a b)
  | .and => some (mkAndP P a b)
  | .lsh => some (mkShl a b)
  | .rsh => some (mkShrP P a b)
  | .neg => some (mkNeg a)
  | .xor => some (mkXor a b)
  | .mov => some b
  | .arsh => mkSarP P a b
  | _ => none

private def aluTP (P : PrepFacts) (op : AluOp) (a b : T) : Option T :=
  (aluT0P P op a b).filter T.small

private theorem aluTP_eq (F : Facts) (op : AluOp) (a b : T) :
    aluTP (prepFacts F) op a b = aluT false F op a b := by
  unfold aluTP aluT aluT0P aluT0 nonzero
  cases op <;> simp [mkEqzP_eq, mkOrP_eq, mkAndP_eq, mkShrP_eq, mkSarP_eq]

private def aluWP (P : PrepFacts) (op : AluOp) (a b : T) : Option T :=
  if op = .rsh ∧ b = .k 32 ∧ UBP P a < 0x100000000 then some (.k 0) else aluTP P op a b

private theorem aluWP_eq (F : Facts) (op : AluOp) (a b : T) :
    aluWP (prepFacts F) op a b = aluW F op a b := by
  unfold aluWP aluW
  have h : (UBP (prepFacts F) a < 0x100000000) ↔ (UB F a < 2 ^ 32) := by
    rw [UInt64.lt_iff_toNat_lt, UBP_toNat]; rfl
  simp [h, aluTP_eq]

/-- Evaluates `mkEqzP` ONCE on `.eq`/`.ne`/`.set` instead of twice (`if nonzero false ... then .k 0 else mkEqz`). -/
private def condTP (P : PrepFacts) (c : JmpCond) (a b : T) : Option (T × Bool) :=
  match c with
  | .eq => some (mkEqzP P (mkSub a b), true)
  | .ne => some (mkEqzP P (mkSub a b), false)
  | .lt => some (mkLtuP P a b, true)
  | .ge => some (mkLtuP P a b, false)
  | .gt => some (mkLtuP P b a, true)
  | .le => some (mkLtuP P b a, false)
  | .set => some (mkEqzP P (mkAndP P a b), false)
  | _ => none

private theorem condTP_eq (F : Facts) (c : JmpCond) (a b : T) :
    condTP (prepFacts F) c a b = condT false F c a b := by
  have hz (x : T) : (if nonzero false F x = true then T.k 0 else mkEqz F x) = mkEqz F x := by
    unfold nonzero
    by_cases h : mkEqz F x = .k 0
    · simp [h]
    · simp [h]
  unfold condTP condT
  cases c <;> simp [hz, mkEqzP_eq, mkLtuP_eq, mkAndP_eq]

private def takenP (P : PrepFacts) (c : JmpCond) (a b : T) : Option Bool :=
  match condTP P c a b with
  | some (.k v, pol) => some ((v != 0) == pol)
  | _ => if a = b then same c else none

private theorem takenP_eq (F : Facts) (c : JmpCond) (a b : T) :
    takenP (prepFacts F) c a b = taken F c a b := by
  unfold takenP taken; rw [condTP_eq]

private def aluCurP (c : Cur) (P : PrepFacts) (op : AluOp) (d : Reg) (b : T) (pc : Nat) : Option Cur :=
  if reg d then (aluWP P op (c.regs d.toNat) b).map fun t => { c with pc, regs := setT c.regs d (tidy c.names t) } else none

private def jumpCurP (c : Cur) (P : PrepFacts) (j : JmpCond) (a b : T) (off : Int16) : Option Cur :=
  (takenP P j a b).map fun t => { c with pc := if t then jumpTargetPc c.pc off else c.pc + 1 }

private def nextP (P : PrepFacts) (c : Cur) : IrOpView → Option (Nat × Cur)
  | .alu64Reg op d a => if reg a then (aluCurP c P op d (c.regs a.toNat) (c.pc + 1)).map (1, ·) else none
  | .alu64Imm op d x => (aluCurP c P op d (.k (sext32To64 x)) (c.pc + 1)).map (1, ·)
  | .lddw d x => if reg d then some (1, { c with pc := c.pc + 2, regs := setT c.regs d (.k x) }) else none
  | .ldx .b8 d a o => (c.load d a o).map (1, ·)
  | .fastFrameLoad .b8 d o => (c.load d 10 o).map (1, ·)
  | .stx .b8 d a o => (c.store d a o).map (1, ·)
  | .fastFrameStoreReg .b8 a o => (c.store 10 a o).map (1, ·)
  | .fastWinStoreReg _ .b8 d a o _ => (c.store d a o).map (1, ·)
  | .ja o => some (1, { c with pc := jumpTargetPc c.pc o })
  | .jcc64Imm j d o x => if reg d then (jumpCurP c P j (c.regs d.toNat) (.k (sext32To64 x)) o).map (1, ·) else none
  | .jcc64Reg j d a o => if reg d && reg a then (jumpCurP c P j (c.regs d.toNat) (c.regs a.toNat) o).map (1, ·) else none
  | .macroOp .zextShift64 3 3 3 d a 0 0 32 0 =>
    if reg d && reg a then some (3, { c with pc := c.pc + 3, regs := setT c.regs d (mkLow32P P (c.regs a.toNat)) }) else none
  | .macroOp .zextShift64 2 2 2 d a 0 0 32 0 =>
    if reg d && reg a then some (2, { c with pc := c.pc + 2, regs := setT c.regs d (mkLow32P P (c.regs a.toNat)) }) else none
  | .macroOp .sextShift64 2 2 2 d a 0 0 32 0 =>
    if reg d && reg a then
      ((aluTP P .lsh (c.regs a.toNat) (.k 32)).bind fun x => aluTP P .arsh x (.k 32)).map fun t =>
        (2, { c with pc := c.pc + 2, regs := setT c.regs d t })
    else none
  | .macroOp .boolCset64 3 2 3 d a b 0 tag 0 =>
    if (reg d && reg a) && (reg b && ((tag >>> 8) &&& 1 != 1) && ((tag >>> 16) &&& 1 != 1)) then
      (takenP P (jmpCondOfU8 (tag &&& 0xFF).toUInt8) (c.regs a.toNat) (c.regs b.toNat)).map fun t =>
        (if t then 2 else 3, { c with pc := c.pc + 3, regs := setT c.regs d (.k (if t then 1 else 0)) })
    else none
  | .macroOp .leaImm64 2 2 2 d a 0 0 x 0 =>
    if reg d && reg a then
      some (2, { c with pc := c.pc + 2, regs := setT c.regs d (mkAdd (c.regs a.toNat) (.k (sext32To64 (Int32.ofUInt32 x)))) })
    else none
  | .macroOp .csel64 2 1 2 d a x y tag imm =>
    let _ := imm
    let rhs := ((tag >>> 16) &&& 0xFF).toUInt8
    if (reg d && reg a) && (reg x && reg y) && (reg rhs && ((tag >>> 8) &&& 1 != 1)) then
      (takenP P (jmpCondOfU8 (tag &&& 0xFF).toUInt8) (c.regs a.toNat) (c.regs rhs.toNat)).map fun t =>
        (if t then 1 else 2, { c with pc := c.pc + 2, regs := setT c.regs d (if t then c.regs x.toNat else c.regs y.toNat) })
    else none
  | .fusedCmpBranch false imm op j d a o x y =>
    if op ≠ .and ∧ (imm || reg a) = true then
      ((aluCurP c P op d (if imm then .k (sext32To64 x) else c.regs a.toNat) (c.pc + 1)).bind fun u =>
        jumpCurP u P j (u.regs d.toNat) (.k (sext32To64 y)) o).map (2, ·)
    else if op = .and ∧ (imm && reg d) = true then
      ((aluWP P .and (c.regs d.toNat) (.k (sext32To64 x))).bind fun t =>
        jumpCurP { c with pc := c.pc + 1 } P j t (.k (sext32To64 y)) o).map (2, ·)
    else none
  | _ => none

private theorem nextP_eq (F : Facts) (c : Cur) (op : IrOpView) :
    nextP (prepFacts F) c op = next F c op := by
  have ha : ∀ o d b p, aluCurP c (prepFacts F) o d b p = c.alu F o d b p := fun o d b p => by
    unfold aluCurP Cur.alu; rw [aluWP_eq]
  have hj : ∀ u j a b o, jumpCurP u (prepFacts F) j a b o = u.jump F j a b o := fun u j a b o => by
    unfold jumpCurP Cur.jump; rw [takenP_eq]
  cases op <;> simp only [nextP, next, ha, hj, mkLow32P_eq, aluTP_eq, takenP_eq, aluWP_eq]
  all_goals rfl

private def runLoop (ir : PackedIrProg) (P : PrepFacts) : Nat → Nat → Cur → Option (Nat × Cur)
  | 0, _, _ => none
  | fuel + 1, acc, c =>
    if c.pc ≥ ir.numSlots then none else
    match ir.getSlot c.pc with
    | .exit => match c.inner with
      | [] => some (acc + 1, c)
      | s :: l => runLoop ir P fuel (acc + 1) (c.leave s l)
    | .callImm f =>
      if decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty then none else
      match c.enter f.toNat with
      | some u => runLoop ir P fuel (acc + 1) u
      | none => none
    | op => match nextP P c op with
      | some (k, u) => runLoop ir P fuel (acc + k) u
      | none => match pairOf ir c op with
        | some u => runLoop ir P fuel (acc + 2) u
        | none => none

private theorem runLoop_eq (ir : PackedIrProg) (F : Facts) :
    ∀ (fuel acc : Nat) (c : Cur),
      runLoop ir (prepFacts F) fuel acc c = (run ir F fuel c).map fun x => (acc + x.1, x.2)
  | 0, _, _ => rfl
  | fuel + 1, acc, c => by
    unfold runLoop run
    by_cases hpc : c.pc ≥ ir.numSlots
    · simp [hpc]
    · simp only [hpc, ↓reduceIte]
      have hadd (k : Nat) (o : Option (Nat × Cur)) :
          (o.map fun x => ((acc + k) + x.1, x.2)) = ((o.map fun x => (x.1 + k, x.2)).map fun x => (acc + x.1, x.2)) := by
        cases o with
        | none => rfl
        | some p => dsimp only [Option.map]; congr 2; omega
      split
      · cases c.inner with
        | nil => rfl
        | cons s l => try dsimp only; rw [runLoop_eq, hadd]
      · split
        · rfl
        · cases c.enter _ with
          | none => rfl
          | some u => try dsimp only; rw [runLoop_eq, hadd]
      · rw [nextP_eq]
        cases next F c _ with
        | some p => rcases p with ⟨k, u⟩; try dsimp only; rw [runLoop_eq, hadd]
        | none =>
          cases pairOf ir c _ with
          | some u => try dsimp only; rw [runLoop_eq, hadd]
          | none => rfl

@[noinline] def runPrep (ir : PackedIrProg) (P : PrepFacts) (fuel : Nat) (c : Cur) : Option (Nat × Cur) :=
  runLoop ir P fuel 0 c

theorem run_eq_runPrep (ir : PackedIrProg) (F : Facts) (fuel : Nat) (c : Cur) :
    run ir F fuel c = runPrep ir (prepFacts F) fuel c := by
  unfold runPrep
  rw [runLoop_eq]
  cases run ir F fuel c with
  | none => rfl
  | some p => rcases p with ⟨k, u⟩; simp

@[noinline] private def runFast (ir : PackedIrProg) (F : Facts) (fuel : Nat) (c : Cur) : Option (Nat × Cur) :=
  runPrep ir (prepFacts F) fuel c

@[csimp] theorem run_eq_fast : @run = @runFast := by
  funext ir F fuel c
  exact run_eq_runPrep ir F fuel c

private def oneP (ir : PackedIrProg) (P : PrepFacts) (c : Cur) : Option (Nat × Cur) :=
  if c.pc ≥ ir.numSlots then none else
  match ir.getSlot c.pc with
  | .exit => match c.inner with
    | [] => none
    | s :: l => some (1, c.leave s l)
  | .callImm f =>
    if decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty then none else (c.enter f.toNat).map (1, ·)
  | op => match nextP P c op with
    | some x => some x
    | none => (pairOf ir c op).map (2, ·)

private def preLoop (ir : PackedIrProg) (P : PrepFacts) : Nat → Nat → Cur → Nat × Cur
  | 0, k, c => (k, c)
  | fuel + 1, k, c => match oneP ir P c with
    | some (j, u) => preLoop ir P fuel (k + j) u
    | none => (k, c)

@[noinline] def prePrep (ir : PackedIrProg) (P : PrepFacts) (fuel k : Nat) (c : Cur) : Nat × Cur :=
  preLoop ir P fuel k c

theorem pre_eq_prePrep (ir : PackedIrProg) (F : Facts) (fuel k : Nat) (c : Cur) :
    pre ir F fuel k c = prePrep ir (prepFacts F) fuel k c := by
  unfold prePrep
  have hone : ∀ u, oneP ir (prepFacts F) u = one ir F u := fun u => by
    unfold oneP one
    split
    · rfl
    · split <;> try rfl
      rw [nextP_eq]
  induction fuel generalizing k c with
  | zero => rfl
  | succ fuel ih =>
    unfold preLoop pre
    rw [hone]
    cases one ir F c with
    | none => rfl
    | some p => rcases p with ⟨j, u⟩; exact ih (k + j) u

@[noinline] private def preFast (ir : PackedIrProg) (F : Facts) (fuel k : Nat) (c : Cur) : Nat × Cur :=
  prePrep ir (prepFacts F) fuel k c

@[csimp] theorem pre_eq_fast : @pre = @preFast := by
  funext ir F fuel k c
  exact pre_eq_prePrep ir F fuel k c

#trjitt_verify_axioms run_eq_fast
#trjitt_verify_axioms pre_eq_fast

end FastWalk

end Trjitt.Backend.X64FundedDiv64
