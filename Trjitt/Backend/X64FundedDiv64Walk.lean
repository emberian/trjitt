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

end Trjitt.Backend.X64FundedDiv64
