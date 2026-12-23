-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.KindGraph

/-!
# The check of a merged graph

For every node the certificate says what the program's state is, in the node's parameters (`KSt`). `chk` starts there and follows
the program instruction by instruction: each one is settled by what is known, or is the node's next operation, on the same operands.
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

/-- A suspended caller. -/
structure KFrame where
  ret : Nat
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
  units : Vl
  cells : List Cell
  /-- Address ranges where the program has stored and the graph has not. -/
  stale : List (Nat × Nat)
  bnds : List Bnd
  /-- Address ranges of the stack and the heap that are still zero. -/
  zero : List (Nat × Nat)
  /-- Variables so far. -/
  n : Nat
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

def KSt.find (σ : KSt) (a : Vl) (w : MemWidth) : Option Vl :=
  (σ.cells.find? fun c => decide (c.a = a ∧ c.w = w)).map (·.x)

/-- Forget what a store may change. -/
def KSt.kill (σ : KSt) (a : Vl) (w : MemWidth) : KSt :=
  { σ with cells := σ.cells.filter fun c => σ.apart c.a c.w.bytes.toNat a w.bytes.toNat }

/-! ## Arithmetic that needs no operation -/

/-- What the result is, if it is a constant or a variable and a constant. `none`: the graph must have the operation. -/
def fold (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : Vl) : Option Vl :=
  match w32, op, a, b with
  | false, .mov, _, b => some b
  | false, .add, .k a, .k b => some (.k (a + b))
  | false, .add, .v i a, .k b => some (.v i (a + b))
  | false, .add, .k a, .v i b => some (.v i (b + a))
  | w32, op, .k a, .k b => (aluV ver w32 imm op a b).map .k
  | _, _, _, _ => none

/-! ## One instruction -/

/-- Limits of the memory a dropped store may be to: the stack and the heap, from their lowest address. -/
structure Lims where
  stack : Nat
  heap : Nat

/-- `[c, c + w)` is stack or heap. -/
def Lims.own (L : Lims) (c w : Nat) : Bool :=
  decide (0x200000000 ≤ c ∧ c + w ≤ 0x200000000 + L.stack) || decide (0x300000000 ≤ c ∧ c + w ≤ 0x300000000 + L.heap)

def offV (off : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt off.toInt)

def KSt.next (σ : KSt) (pc : Nat) : KSt := { σ with pc := pc, units := σ.units.plus (0 - 1) }
def KSt.def (σ : KSt) (r : Reg) : KSt := { σ.set r (some (.v σ.n 0)) with n := σ.n + 1 }

/-- An operation of two operands, and the rest of the tree. -/
def stepAlu (ver : Version) (σ : KSt) (w32 imm : Bool) (op : AluOp) (d : Reg) (a b : Option Vl) (t : GTree) : Option (KSt × GTree) :=
  match a, b with
  | some a, some b =>
    match fold ver w32 imm op a b with
    | some x => some (σ.set d (some x), t)
    | none =>
      match t with
      | .op (.alu w32' imm' op' a' b') t => if w32 = w32' ∧ imm = imm' ∧ op = op' ∧ a = a' ∧ b = b' then some (σ.def d, t) else none
      | _ => none
  | _, _ => none

/-- A word that nothing has written yet. -/
def KSt.blank (L : Lims) (σ : KSt) (a : Vl) (w : MemWidth) : Bool :=
  match a with
  | .k c => L.own c.toNat w.bytes.toNat && σ.zero.any fun s => decide (s.1 ≤ c.toNat ∧ c.toNat + w.bytes.toNat ≤ s.2)
  | .v _ _ => false

def stepLoad (L : Lims) (σ : KSt) (w : MemWidth) (d : Reg) (a : Option Vl) (t : GTree) : Option (KSt × GTree) :=
  match a with
  | none => none
  | some a =>
    match σ.find a w with
    | some x => some (σ.set d (some x), t)
    | none =>
      if σ.blank L a w then some (σ.set d (some (.k 0)), t) else
      match t with
      | .op (.load w' a') t =>
        if w = w' ∧ a = a' ∧ σ.fresh a w.bytes.toNat = true then
          some ({ σ.def d with cells := ⟨a, w, .v σ.n 0⟩ :: σ.cells }, t)
        else none
      | _ => none

/-- A cell for what was stored: the whole word, or a constant. -/
def stored (a : Vl) (w : MemWidth) (x : Vl) : List Cell :=
  match w, x with
  | .b8, x => [⟨a, .b8, x⟩]
  | _, _ => []

/-- A store to the stack or heap that the graph leaves out. `τ`: the state after it, but for that. -/
def dropStore (L : Lims) (τ : KSt) (w : MemWidth) (a : Vl) (t : GTree) : Option (KSt × GTree) :=
  match a with
  | .k c => if L.own c.toNat w.bytes.toNat then some ({ τ with stale := (c.toNat, c.toNat + w.bytes.toNat) :: τ.stale }, t) else none
  | .v _ _ => none

/-- What of the ranges is left without `[l, h)`. -/
def cutRange (l h : Nat) (z : List (Nat × Nat)) : List (Nat × Nat) := z.flatMap fun s => [(s.1, min s.2 l), (max s.1 h, s.2)].filter fun s => decide (s.1 < s.2)

/-- What is still zero after a store. -/
def KSt.cutZero (σ : KSt) (w : MemWidth) (a : Vl) : List (Nat × Nat) :=
  match σ.span a with
  | some (l, h) => cutRange l (h + w.bytes.toNat) σ.zero
  | none => []

/-- What is known after a store. -/
def KSt.put (σ : KSt) (w : MemWidth) (a x : Vl) : KSt := { σ with cells := stored a w x ++ (σ.kill a w).cells, zero := σ.cutZero w a }

def stepStore (L : Lims) (σ : KSt) (w : MemWidth) (a x : Option Vl) (t : GTree) : Option (KSt × GTree) :=
  match a, x with
  | some a, some x =>
    match t with
    | .op (.store w' a' x') t' => if w = w' ∧ a = a' ∧ x = x' then some (σ.put w a x, t') else dropStore L (σ.put w a x) w a t
    | _ => dropStore L (σ.put w a x) w a t
  | _, _ => none

def pushFrame (σ : KSt) (ret : Nat) (bump : UInt64) : Option KSt :=
  match σ.reg 10 with
  | some (.k c) => some { σ.set 10 (some (.k (c + bump))) with frames := ⟨ret, σ.reg 6, σ.reg 7, σ.reg 8, σ.reg 9, c⟩ :: σ.frames }
  | _ => none

def popFrame (σ : KSt) : Option (KSt × Nat) :=
  match σ.frames with
  | [] => none
  | f :: l => some ({ ((((σ.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9).set 10 (some (.k f.r10)) with frames := l }, f.ret)

/-- Variable `i` is worth `z`. -/
def Vl.put (i : Nat) (z : UInt64) : Vl → Vl
  | .k c => .k c
  | .v j c => if j = i then .k (z + c) else .v j c

def KFrame.put (i : Nat) (z : UInt64) (f : KFrame) : KFrame :=
  { f with r6 := f.r6.map (.put i z), r7 := f.r7.map (.put i z), r8 := f.r8.map (.put i z), r9 := f.r9.map (.put i z) }

def KSt.learn (σ : KSt) (i : Nat) (z : UInt64) : KSt :=
  { σ with regs := σ.regs.map (·.map (.put i z)), frames := σ.frames.map (.put i z), units := σ.units.put i z,
           cells := σ.cells.map fun c => ⟨c.a.put i z, c.w, c.x.put i z⟩, bnds := σ.bnds.map fun b => ⟨b.a.put i z, b.lo, b.hi⟩ }

/-- What a branch says on the side where `a` equals the constant `b`. -/
def KSt.equal (σ : KSt) (a b : Vl) : KSt :=
  match a, b with
  | .v i c, .k y => σ.learn i (y - c)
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
        | some a, .op (.endian e' a') t => if e = e' ∧ a = a' then go (some (σ.def d, t)) else none
        | _, _ => none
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
      if tgt ≥ P.numSlots || P.insns[tgt]!.isNone || σ.frames.length + 1 ≥ P.cfg.maxCallDepth then none
      else (pushFrame σ nx (callFrameBump P.version P.cfg)).map fun σ => .one (σ.next tgt) t
    | .exit =>
      match popFrame σ with
      | some (τ, ret) => some (.one (τ.next ret) t)
      | none =>
        match t with
        | .done r u => if σ.frames = [] ∧ σ.reg 0 = some r ∧ σ.units.plus (0 - 1) = u then some .halt else none
        | _ => none
    | .callSyscall _ | .callReg _ => none
where
  branch (σ : KSt) (w32 : Bool) (c : JmpCond) (a b : Option Vl) (taken nx : Nat) (t : GTree) : Option Next :=
    match a, b with
    | some (.k x), some (.k y) => some (.one (σ.next (if jccV w32 c x y then taken else nx)) t)
    | some a, some b =>
      match t with
      | .br w32' c' a' b' yes no => if w32 = w32' ∧ c = c' ∧ a = a' ∧ b = b' then
          some (.two ((if w32 = false ∧ c = .eq then σ.equal a b else σ).next taken) yes ((if w32 = false ∧ c = .ne then σ.equal a b else σ).next nx) no) else none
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
  f.ret == g.ret && f.r10 == g.r10 && entReg args f.r6 g.r6 && entReg args f.r7 g.r7 && entReg args f.r8 g.r8 && entReg args f.r9 g.r9

/-- What the certificate says of the target (`τ`) holds in the state `σ`, when the parameters are `args`. -/
def entails (σ τ : KSt) (args : Array Vl) : Bool :=
  σ.pc == τ.pc && args.size == τ.n && args.all (·.ok σ.n) && τ.regs.size == 11 &&
  (List.range 11).all (fun r => entReg args (τ.regs.getD r none) (σ.regs.getD r none)) &&
  σ.frames.length == τ.frames.length && (τ.frames.zip σ.frames).all (fun q => entFrame args q.1 q.2) &&
  σ.units == τ.units.sub args &&
  τ.cells.all (fun c => σ.find (c.a.sub args) c.w == some (c.x.sub args)) &&
  σ.stale.all (fun s => τ.stale.any fun t => decide (t.1 ≤ s.1 ∧ s.2 ≤ t.2)) &&
  τ.zero.all (fun s => σ.zero.any fun t => decide (t.1 ≤ s.1 ∧ s.2 ≤ t.2)) &&
  τ.bnds.all (fun b => match σ.span (b.a.sub args) with | some (l, h) => decide (b.lo.toNat ≤ l ∧ h ≤ b.hi.toNat) | none => false)

/-! ## System calls -/

/-- Memory a call reads or writes: from the address in a register, a number of bytes that is fixed or in a register. -/
inductive Part where
  | fixed (r : Reg) (n : Nat)
  | upTo (r len : Reg)
  deriving DecidableEq, Repr

/-- What each system call reads and writes at most. `none`: anything. -/
structure CallSpec where
  reads : UInt32 → Option (List Part)
  writes : UInt32 → Option (List Part)

/-- A part as an address and a number of bytes, where they are known. -/
def KSt.part (σ : KSt) : Part → Option (Vl × Nat)
  | .fixed r n => (σ.reg r).map (·, n)
  | .upTo r l => match σ.reg r, σ.reg l with
    | some a, some (.k n) => some (a, n.toNat)
    | _, _ => none

/-- Nothing the call reads is stale. -/
def KSt.readable (σ : KSt) (ps : Option (List Part)) : Bool :=
  σ.stale.isEmpty || match ps with
    | none => false
    | some ps => ps.all fun q => match σ.part q with
      | some (a, n) => σ.fresh a n
      | none => false

/-- Forget one part that the call may write. `σ`: the state at the call. -/
def KSt.spoil1 (σ τ : KSt) (q : Part) : KSt :=
  match σ.part q with
  | some (a, n) => { τ with cells := τ.cells.filter (fun c => σ.apart c.a c.w.bytes.toNat a n), zero := match σ.span a with | some (l, h) => cutRange l (h + n) τ.zero | none => [] }
  | none => { τ with cells := [], zero := [] }

/-- Forget what the call may write. -/
def KSt.spoil (σ : KSt) : Option (List Part) → KSt
  | none => { σ with cells := [], zero := [] }
  | some ps => ps.foldl σ.spoil1 σ

/-- The state after a call: its answer and the units are new variables. -/
def KSt.after (σ : KSt) (C : CallSpec) (h : UInt32) : KSt :=
  let τ := σ.spoil (C.writes h)
  { τ.set 0 (some (.v σ.n 0)) with pc := σ.pc + 1, units := .v (σ.n + 1) 0, n := σ.n + 2 }

/-- The program is at the call that ends the tree, with the same operands, and goes on as the target says. -/
def callOk (P : VerifiedProgram) (C : CallSpec) (A : Array KSt) (σ : KSt) (t : GTree) : Bool :=
  match t with
  | .call h regs u j args =>
    decide (σ.pc < P.numSlots) && decide (P.insns[σ.pc]! = some (.callSyscall h)) && regs.size == 5 &&
      (List.range 5).all (fun i => σ.regs.getD (i + 1) none == some (regs.getD i (.k 0))) && u == σ.units.plus (0 - 1) && σ.readable (C.reads h) &&
      match A[j]? with
      | some τ => entails (σ.after C h) τ args
      | none => false
  | _ => false

/-- Follow the program from `σ` along the tree. The fuel counts instructions and checks. -/
def chk (P : VerifiedProgram) (L : Lims) (C : CallSpec) (A : Array KSt) : Nat → KSt → GTree → Bool
  | 0, _, _ => false
  | n + 1, σ, t =>
    match t with
    | .miss => true
    | .op (.within a lo hi) t => a.ok σ.n && chk P L C A n { σ with bnds := ⟨a, lo, hi⟩ :: σ.bnds } t
    | t =>
      let arrived := match t with
        | .jump j args => match A[j]? with
          | some τ => entails σ τ args
          | none => false
        | _ => false
      arrived || callOk P C A σ t || match kstep P L σ t with
        | some (.one σ t) => chk P L C A n σ t
        | some (.two σ t τ u) => chk P L C A n σ t && chk P L C A n τ u
        | some .halt => true
        | none => false

/-- Every value in a certificate's state is made of its parameters. -/
def optOk (n : Nat) (x : Option Vl) : Bool := match x with | none => true | some v => v.ok n

def KSt.wf (L : Lims) (τ : KSt) : Bool :=
  τ.stale.all (fun s => decide (s.2 ≤ s.1) || L.own s.1 (s.2 - s.1)) &&
  τ.regs.all (optOk τ.n) && τ.frames.all (fun f => optOk τ.n f.r6 && optOk τ.n f.r7 && optOk τ.n f.r8 && optOk τ.n f.r9) && τ.units.ok τ.n &&
    τ.cells.all (fun c => c.a.ok τ.n && c.x.ok τ.n) && τ.bnds.all (fun b => b.a.ok τ.n)

structure KCert where
  graph : Graph
  states : Array KSt
  /-- For every node, enough instructions. -/
  fuel : Nat

/-- What a program finds in its registers. Its variables: what `r2` holds, and the units. -/
def startRegs : Array (Option Vl) :=
  #[some (.k 0), some (.k 0x400000000), some (.v 0 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0), some (.k 0x200001000)]

def startSt (P : VerifiedProgram) (L : Lims) : KSt :=
  { pc := P.entryPc, regs := startRegs, frames := [], units := .v 1 0, cells := [], stale := [], bnds := [], n := 2,
    zero := [(0x200000000, 0x200000000 + L.stack), (0x300000000, 0x300000000 + L.heap)] }

/-- **The check.** Node 0 is where the program starts. -/
def certifyKind (P : VerifiedProgram) (L : Lims) (S : CallSpec) (C : KCert) : Bool :=
  !P.cfg.enableStackFrameGaps && C.states.all (KSt.wf L) && (match C.states[0]? with | some σ => entails (startSt P L) σ #[.v 0 0, .v 1 0] | none => false) &&
  (List.range C.states.size).all fun j => match C.states[j]? with | some σ => chk P L S C.states C.fuel σ (C.graph.nodes.getD j .miss) | none => true

end Trjitt.Decompile.Kind
