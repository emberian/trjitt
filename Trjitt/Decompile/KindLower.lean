-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindWritten
import Trjitt.Decompile.KindPlace
import Trjitt.Decompile.KindNextUse
import Std.Data.TreeSet.Basic

/-!
# The allocator that writes a merged graph's code

`lowerKind` writes a graph as one sBPF program. All here is advice: which registers and words of the stack hold what, and which instruction comes next (`Pen`).
`scribe` writes them down and keeps the notes, so what comes out is right by its making (`KindWritten.lean`), whatever is decided here.

The registers `r0 .. r9` hold values of the graph; what does not fit goes to words of the stack that the graph does not touch. The first jump that
is written to a node decides where the node finds its parameters: where they are just then. The others move them there.

What has to hold at a node is only known when all jumps to it are written: how far the journal is, what is in it, bounds, known words of memory. The
first jump proposes, and where another one can not keep to it the claim is weakened and all is written again (`Claim`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

def immOf (c : UInt64) : Option Int32 := let i := Int32.ofUInt32 c.toUInt32; if sext32To64 i = c then some i else none

/-- `a - b` as an offset of an instruction. -/
def near (a b : UInt64) : Option Int16 :=
  let i := Int16.ofInt (Int64.ofUInt64 (a - b)).toInt
  if offV i = a - b then some i else none

/-! ## The graph in one line -/

def Vl.vars : Vl → List Nat | .k _ => [] | .v i _ => [i]

def GTree.uses : GTree → Nat → Array (Array Nat) → Array (Array Nat)
  | .op o k, p, u => k.uses (p + 1) <| match o with
    | .alu _ _ _ a b => add (add u a p) b p
    | .endian _ a | .load _ a => add u a p
    | .store _ a x => add (add u a p) x p
  | .br _ _ a b y n, p, u => y.uses (p + 1 + n.size) (n.uses (p + 1) (add (add u a p) b p))
  | .jump _ args, p, u => args.foldl (add · · p) u
  | .done r x, p, u => add (add u r p) x p
  | .call _ regs x _ args, p, u => args.foldl (add · · p) (regs.foldl (add · · p) (add u x p))
  | .miss, _, u => u
where
  add (u : Array (Array Nat)) (x : Vl) (p : Nat) : Array (Array Nat) := match x with
    | .k _ => u
    | .v i _ => (if u.size ≤ i then u ++ Array.replicate (i + 1 - u.size) #[] else u).modify i (·.push p)

/-- Constants that an instruction can not hold, and where in the tree a register with them is of use. -/
abbrev Consts := Std.HashMap UInt64 (Array Nat)

@[inline] private def addUse (u : Consts) (c : UInt64) (p : Nat) : Consts :=
  u.alter c fun old => some ((old.getD #[]).push p)

def GTree.consts : GTree → Nat → Consts → Consts
  | .op o k, p, u => k.consts (p + 1) <| match o with
    | .alu _ _ _ a b => add (add u a p) b p
    | .endian _ a | .load _ a => add u a p
    | .store _ a x => add (add u a p) x p
  | .br _ _ a b y n, p, u => y.consts (p + 1 + n.size) (n.consts (p + 1) (add (add u a p) b p))
  | _, _, u => u
where
  add (u : Consts) (x : Vl) (p : Nat) : Consts := match x with
    | .k c => if (immOf c).isSome || (c ≥ 0x200000000 && c < 0x300000000) then u else addUse u c p
    | .v .. => u

/-! ## The writer's state -/

/-- What the first jump to a node claimed, or what is left of that. -/
structure Claim where
  top : UInt64 := 0
  raised : Nat := 0
  /-- How far the journal is differs from way to way: it is the parameter that no operation reads. -/
  moving : Bool := false
  deriving Inhabited

/-- What the writer learned in the rounds before. Places are pairs of a node and a position in its tree. -/
structure Plan where
  claims : Array Claim
  /-- What a jump passes to a node where the journal moves, by its place in the graph as it was built. -/
  tops : Std.HashMap (Nat × Nat) Vl := {}
  /-- That place for the place where the writer sees the jump. -/
  ids : Std.HashMap (Nat × Nat) Nat := {}
  deriving Inhabited

def Plan.extra (p : Plan) : Array Bool := p.claims.map (·.moving)
def Plan.ghost (p : Plan) (j q : Nat) : Vl := p.tops.getD (j, q) (.k q.toUInt64)

/-- Where a node finds things. -/
structure Entry where
  regs : Array (Option Vl)
  /-- Words of the stack, by number in the pool, and what they hold. -/
  words : List (Nat × Vl)
  st : QSt
  deriving Inhabited

/-- The state in a tree. -/
structure Lo where
  regs : Array (Option Vl) := Array.replicate 10 none
  words : Array (Option Vl)
  st : QSt
  deriving Inhabited

structure LW where
  /-- What to write next. -/
  pens : Array Pen := #[]
  entries : Array (Option Entry)
  plan : Plan
  /-- Newly proposed or weakened entries. A weakened node needs fresh code. -/
  dirty : Array Nat := #[]
  /-- The graph has to have another shape: all is written again. -/
  again : Bool := false
  lo : Lo
  /-- Why some code is missing. -/
  why : Array String := #[]
  deriving Inhabited

/-- What to remember along a way: the words of the pool, where we are in the tree, and where this side of it ends. -/
structure Spot where
  node : Nat
  words : Array (Option Vl)
  pos : Nat
  stop : Nat
  deriving Inhabited

structure LEnv where
  L : Lims
  S : CallSpec
  G : Graph
  states : Array KSt
  Y : Lay
  /-- Addresses of words for the code's own use. -/
  pool : Array UInt64
  /-- All that the code may write for itself. -/
  mine : List (Nat × Nat)
  tables : Bool
  /-- By node: the constants of its tree, and those worth a register when it starts. -/
  consts : Array Consts := #[]
  wanted : Array (List UInt64) := #[]

abbrev LM := StateT LW (Except String)

section
variable (E : LEnv)

def pen (p : Pen) : LM Unit := modify fun w => { w with pens := w.pens.push p }
def emitI (i : Insn) : LM Unit := pen (.put i)
def modLo (f : Lo → Lo) : LM Unit := modify fun w => { w with lo := f w.lo }
def setR (r : Nat) (x : Option Vl) : LM Unit := modLo fun l => { l with regs := l.regs.setIfInBounds r x }
/-- A word gets a value. The words behind the last one that was ever used are not there yet. -/
def putWord (a : Array (Option Vl)) (j : Nat) (x : Option Vl) : Array (Option Vl) := (if j < a.size then a else a ++ Array.replicate (j + 1 - a.size) none).setIfInBounds j x
def setW (j : Nat) (x : Option Vl) : LM Unit := modLo fun l => { l with words := putWord l.words j x }

/-- What is needed from here on: the uses in this tree, where we are, and where it ends. -/
structure Near where
  uses : Array (Array Nat)
  pos : Nat
  stop : Nat
  /-- Needed at any rate. -/
  pinned : List Nat := []
  /-- Words that nothing may be put aside in, whatever they hold. -/
  held : List Nat := []
  consts : Consts := {}

def Near.next (N : Near) (i : Nat) : Option Nat :=
  if N.pinned.contains i then some N.pos else nextBefore (N.uses.getD i #[]) N.pos N.stop

/-- Where a constant is of use next. -/
def Near.nextConst (N : Near) (c : UInt64) : Option Nat :=
  nextBefore (N.consts.getD c #[]) N.pos N.stop

def sameBase : Vl → Vl → Bool
  | .v i _, .v j _ => i == j
  | _, _ => false

/-- The place holds the variable of `x`, moved by some constant. -/
def holds (y : Option Vl) (x : Vl) : Bool := match y with | some y => sameBase y x | none => false

/-- The first place from `i` on that holds the variable of `x`. -/
@[specialize] def scan (a : Array (Option Vl)) (x : Vl) (skip : Nat → Bool) (i : Nat) : Option Nat :=
  if h : i < a.size then if holds a[i] x && !skip i then some i else scan a x skip (i + 1) else none
termination_by a.size - i

/-- How far a register is from holding `x`: it does, an addition is missing, or one of a constant that needs a register. -/
def farFrom (y : Option Vl) (x : Vl) : Nat := match y, x with
  | some (.v _ c), .v _ d => if c = d then 0 else if (immOf (d - c)).isSome then 1 else 2
  | _, _ => 3

/-- A register that holds the variable of `x`: the one that is nearest to `x` itself. -/
def Lo.inReg (l : Lo) (x : Vl) (skip : Nat → Bool := fun _ => false) : Option Nat :=
  match scan l.regs x skip 0 with
  | none => none
  | some r => if farFrom l.regs[r]! x = 0 then some r else
    let q := (List.range l.regs.size).foldl (init := (r, farFrom l.regs[r]! x)) fun q s => if s > r && holds l.regs[s]! x && !skip s then (let f := farFrom l.regs[s]! x; if f < q.2 then (s, f) else q) else q
    some q.1
@[inline] def Lo.inWord (l : Lo) (x : Vl) (skip : Nat → Bool := fun _ => false) : Option Nat := scan l.words x skip 0

def Near.idle (N : Near) (y : Option Vl) : Bool := match y with | some (.v i _) => (N.next i).isNone | _ => true

/-- A word that nobody needs: one that was used before, or the next. The first two have their own use. -/
def Near.free (N : Near) (ws : Array (Option Vl)) (pool : Nat) (taken : Nat → Bool := fun _ => false) : Option Nat :=
  match (Array.range ws.size).findSome? fun k => if 2 ≤ k && !taken k && N.idle ws[k]! then some k else none with
  | some k => some k
  | none => (List.range 64).findSome? fun i => let k := max 2 ws.size + i; if k < pool && !taken k then some k else none

def freeWord (N : Near) : LM Nat := do
  match N.free (← get).lo.words E.pool.size (N.held.contains ·) with
  | some j => return j
  | none => throw "no word is free"

/-- The address of a word of the pool is near `r10`, or it is not used. -/
def wordOffset (j : Nat) : LM Int16 := match near E.pool[j]! E.Y.fp with | some o => return o | none => throw "a word is far"

/-- Before register `r` gets something else: keep what is needed. -/
def vacate (N : Near) (r : Nat) : LM Unit := do
  let l := (← get).lo
  if let some (.v i c) := l.regs[r]! then
    if (N.next i).isSome then
      let elsewhere := (l.inReg (.v i c) (· == r)).isSome || (l.inWord (.v i c)).isSome
      if !elsewhere then
        let j ← freeWord E N
        emitI (.stx .b8 10 r.toUInt8 (← wordOffset E j))
        setW j (some (.v i c))
  setR r none

/-- A register for something new. -/
def grab (N : Near) (keep : List Nat) : LM Nat := do
  let l := (← get).lo
  let cost (r : Nat) : Nat := match l.regs[r]! with
    | none => 1000000000
    | some (.k c) => match N.nextConst c with
      | none => 900000000
      | some p => 1000000 + (p - N.pos)
    | some (.v i c) => match N.next i with
      | none => 1000000000
      | some p =>
        let copy := (l.inReg (.v i c) (· == r)).isSome || (l.inWord (.v i c)).isSome
        (p - N.pos) + if copy then 1000000 else 0
  let best := (List.range 10).foldl (init := none) fun (b : Option (Nat × Nat)) r => if keep.contains r then b else match b with
    | some (_, f) => if cost r > f then some (r, cost r) else b
    | none => some (r, cost r)
  let some (r, _) := best | throw "no register"
  vacate E N r
  return r

def loadConst (r : Nat) (c : UInt64) : LM Unit := do
  match immOf c with
  | some i => emitI (.alu64Imm .mov r.toUInt8 i)
  | none => emitI (.lddw r.toUInt8 c)
  setR r (some (.k c))

def findR (p : Vl → Bool) : LM (Option Nat) := do
  let l := (← get).lo
  return l.regs.findIdx? fun y => match y with | some x => p x | none => false

/-- Add a constant to a register that may be changed. -/
def addTo (N : Near) (keep : List Nat) (r : Nat) (d : UInt64) : LM Unit := do
  if d = 0 then return
  let some x := (← get).lo.regs[r]! | throw "add"
  match immOf d with
  | some i => emitI (.alu64Imm .add r.toUInt8 i)
  | none =>
    let l := (← get).lo
    match (List.range 10).find? fun s => s != r && (l.regs[s]! == some (.k d) || l.regs[s]! == some (.k (0 - d))) with
    | some s => emitI (.alu64Reg (if l.regs[s]! == some (.k d) then .add else .sub) r.toUInt8 s.toUInt8)
    | none =>
      if (List.range 10).all (r :: keep).contains then
        -- no register is left for the constant: some steps
        let back := d ≥ 0x8000000000000000
        let m := if back then 0 - d else d
        let q := (m / 0x40000000).toNat
        if q > 24 then throw "no register for a constant"
        for _ in List.range q do emitI (.alu64Imm .add r.toUInt8 (if back then -0x40000000 else 0x40000000))
        if m % 0x40000000 != 0 then if let some i := immOf (if back then 0 - m % 0x40000000 else m % 0x40000000) then emitI (.alu64Imm .add r.toUInt8 i)
      else
        let t ← grab E N (r :: keep)
        emitI (.lddw t.toUInt8 d); setR t (some (.k d))
        emitI (.alu64Reg .add r.toUInt8 t.toUInt8)
  setR r (some (x.plus d))

/-- Put `x`, which is not a constant, into register `r`, whose content nobody needs any more but for `x` itself. -/
def place_ (N : Near) (keep : List Nat) (r : Nat) (x : Vl) : LM Unit := do
  let l := (← get).lo
  let c := x.plus 0 |> fun x => match x with | .v _ c => c | .k c => c
  let offset (y : Option Vl) : UInt64 := match y with | some (.v _ d) => c - d | _ => 0
  if !holds l.regs[r]! x then
    match l.inReg x with
    | some s =>
      match immOf (offset l.regs[s]!) with
      | some _ => emitI (.alu64Reg .mov r.toUInt8 s.toUInt8); setR r l.regs[s]!
      | none => emitI (.lddw r.toUInt8 (offset l.regs[s]!)); emitI (.alu64Reg .add r.toUInt8 s.toUInt8); setR r (some x)
    | none =>
      let some k := l.inWord x | throw s!"{reprStr x} is lost, wanted in r{r}"
      emitI (.ldx .b8 r.toUInt8 10 (← wordOffset E k)); setR r l.words[k]!
  let d := offset (← get).lo.regs[r]!
  if d != 0 then addTo E N keep r d
  setR r (some x)

/-- A register that holds a value of the variable of `x`, moved by some constant. -/
def someReg (N : Near) (keep : List Nat) (x : Vl) : LM Nat := do
  let l := (← get).lo
  if let some r := l.inReg x then return r
  match l.inWord x with
  | some j =>
    let r ← grab E N keep
    emitI (.ldx .b8 r.toUInt8 10 (← wordOffset E j))
    setR r l.words[j]!
    return r
  | none => throw s!"{reprStr x} is lost"

/-- A register that holds `x`. `own`: it will be overwritten. -/
def regOf (N : Near) (keep : List Nat) (x : Vl) (own : Bool := false) : LM Nat := do
  let after := { N with pos := N.pos + 1 }
  match x with
  | .k c =>
    if !own then if let some r ← findR (· == x) then return r
    let r ← grab E N keep
    loadConst r c
    return r
  | .v i c =>
    let exact ← findR (· == x)
    if let some r := exact then if !own then return r
    let r ← match exact with | some r => pure r | none => someReg E N keep x
    let have_ := match (← get).lo.regs[r]! with | some (.v _ d) => d | _ => 0
    -- may this register be changed?
    let l := (← get).lo
    let copy := (l.inReg x (· == r)).isSome || (l.inWord x).isSome
    -- a small step may be taken back later, a far one is better made in another register
    if !keep.contains r && ((after.next i).isNone || copy || (!own && have_ != c && (immOf (c - have_)).isSome)) then
      addTo E N keep r (c - have_)
      return r
    let d ← grab E N (r :: keep)
    if (immOf (c - have_)).isNone then
      -- the constant and the variable, in the constant's register
      match l.regs.findIdx? (· == some (.k (c - have_))) with
      | some k => if k = d then emitI (.lddw d.toUInt8 (c - have_)) else emitI (.alu64Reg .mov d.toUInt8 k.toUInt8)
      | none => emitI (.lddw d.toUInt8 (c - have_))
      setR d (some (.k (c - have_)))
      emitI (.alu64Reg .add d.toUInt8 r.toUInt8)
      setR d (some x)
      return d
    emitI (.alu64Reg .mov d.toUInt8 r.toUInt8)
    setR d (l.regs[r]!)
    addTo E N (r :: keep) d (c - have_)
    return d

/-- A register and an offset that make the address `a`. -/
def address (N : Near) (keep : List Nat) (a : Vl) : LM (Nat × Int16) := do
  match a with
  | .k c =>
    if let some o := near c E.Y.fp then return (10, o)
    let l := (← get).lo
    for r in List.range 10 do
      if let some (.k d) := l.regs[r]! then if let some o := near c d then return (r, o)
    let r ← grab E N keep
    loadConst r c
    return (r, 0)
  | .v _ c =>
    let r ← someReg E N keep a
    let have_ := match (← get).lo.regs[r]! with | some (.v _ d) => d | _ => 0
    match near c have_ with
    | some o => return (r, o)
    | none => return (← regOf E N keep a, 0)

/-! ## Operations -/

/-- `if c a b` somewhere else, with a constant on the right. `w32`: it looks at 32 bits only. -/
def jumpIf (N : Near) (c : JmpCond) (a b : Vl) (w32 : Bool := false) : LM Unit := do
  let (c, a, b) := match a, b with | .k _, .v .. => (swapped c, b, a) | _, _ => (c, a, b)
  let r ← regOf E N [] a
  let other : LM Unit := do let s ← regOf E N [r] b; pen (.jump (if w32 then .jcc32Reg c r.toUInt8 s.toUInt8 0 else .jcc64Reg c r.toUInt8 s.toUInt8 0))
  match b with
  | .k x => match immOf x with
    | some i => pen (.jump (if w32 then .jcc32Imm c r.toUInt8 0 i else .jcc64Imm c r.toUInt8 0 i))
    | none => other
  | _ => other

def modSt (f : KSt → KSt) : LM Unit := modLo fun l => { l with st := { l.st with st := f l.st.st } }

/-- Store `x` at `a`. -/
def put_ (N : Near) (keep : List Nat) (w : MemWidth) (a x : Vl) : LM Unit := do
  match x with
  | .k c => if let some i := immOf c then
      let (r, o) ← address E N keep a
      emitI (.stImm w r.toUInt8 o i)
      return
  | _ => pure ()
  let s ← regOf E N keep x
  let (r, o) ← address E N (s :: keep) a
  emitI (.stx w r.toUInt8 s.toUInt8 o)

/-- A heap address that is only known to be in its region: ask, then the `n` bytes need no journal. -/
def heapOnly (N : Near) (a : Vl) (n : Nat) : LM Unit := do
  if E.Y.free then return
  let s := (← get).lo.st
  if let some (l, h) := s.st.span a then
    if 0x300000000 ≤ l && h < 0x400000000 && !s.mine E.L a n && n ≤ E.L.heap then
      let x := a.plus (0 - 0x300000000)
      let m := (E.L.heap - n).toUInt64
      jumpIf E N .gt x (.k m)
      modSt fun σ => σ.side false .gt x (.k m) false

/-- The eight bytes of an account that `a` is in, before they change. -/
def logWord (N : Near) (a : Vl) : LM Unit := do
  let s := (← get).lo.st
  let a0 := match a with | .v i c => Vl.v i (c - c % 8) | .k c => .k (c - c % 8)
  if !(match s.st.span s.top with | some (_, h) => decide (h + 16 ≤ E.Y.jEnd) | none => false) then
    match s.top with
    | .k _ => throw "the journal is full"
    | .v .. =>
      -- some room for what follows
      let x := s.top.plus (0 - E.Y.jnl)
      let n := (16 * (E.Y.pairs - 16) - 1).toUInt64
      jumpIf E N .gt x (.k n)
      modSt fun σ => σ.side false .gt x (.k n) false
  let b ← regOf E N [] a0
  let (t, o) ← address E N [b] s.top
  let (t', o') ← address E N [b, t] (s.top.plus 8)
  let d ← grab E N [b, t, t']
  pen (.log (.ldx .b8 d.toUInt8 b.toUInt8 0) (.stx .b8 t'.toUInt8 d.toUInt8 o') (.stx .b8 t.toUInt8 b.toUInt8 o))
  modLo fun l => { l with st := { l.st with top := l.st.top.plus 16, logged := a0 :: l.st.logged } }

def lowOp (N : Near) (o : GOp) : LM Unit := do
  let n := (← get).lo.st.st.n
  let dead := (N.next n).isNone
  let after : Near := { N with pos := N.pos + 1 }
  match o with
  | .alu w32 _ op a b =>
    if dead && calm op then pen .skip; return
    if op = .mov then
      let r ← regOf E N [] b
      let d ← match b with
        | .v i _ => if (after.next i).isNone then pure r else grab E N [r]
        | _ => grab E N [r]
      emitI (if w32 then .alu32Reg .mov d.toUInt8 r.toUInt8 else .alu64Reg .mov d.toUInt8 r.toUInt8)
      modSt fun σ => { σ with n := σ.n + 1 }
      setR d (some (.v n 0))
      return
    -- the operand that dies, or the constant, on the side where it helps
    let gone (x : Vl) : Bool := match x with | .v i _ => (after.next i).isNone | _ => false
    let (a, b) := if commutes op && (match a, b with | .k _, .v .. => true | .v .., .v .. => gone b && !gone a | _, _ => false) then (b, a) else (a, b)
    match b with
    | .k c => if let some i := immOf c then
        let d ← regOf E N [] a true
        emitI (if w32 then .alu32Imm op d.toUInt8 i else .alu64Imm op d.toUInt8 i)
        modSt fun σ => { σ with n := σ.n + 1 }
        setR d (some (.v n 0))
        return
    | _ => pure ()
    let s ← regOf E N [] b
    let d ← regOf E N [s] a true
    if d = s then throw "one register for both"
    emitI (if w32 then .alu32Reg op d.toUInt8 s.toUInt8 else .alu64Reg op d.toUInt8 s.toUInt8)
    modSt fun σ => { σ with n := σ.n + 1 }
    setR d (some (.v n 0))
  | .endian e a =>
    if dead then pen .skip; return
    let d ← regOf E N [] a true
    emitI (.endian e d.toUInt8)
    modSt fun σ => { σ with n := σ.n + 1 }
    setR d (some (.v n 0))
  | .load w a =>
    let (r, o) ← address E N [] a
    let now := (← get).lo.regs
    let again := r < 10 && match now[r]! with | some (.v i _) => (after.next i).isNone | _ => false
    let d ← if again then pure r else grab E N [r]
    emitI (.ldx w d.toUInt8 r.toUInt8 o)
    modSt fun σ => ({ σ with n := σ.n + 1, cells := if E.tables then ⟨a, w, .v σ.n 0⟩ :: σ.cells else [] }).bound (.v σ.n 0) 0 (top w)
    setR d (if dead then none else some (.v n 0))
  | .store w a x =>
    heapOnly E N a w.bytes.toNat
    let s := (← get).lo.st
    if !E.Y.free && !s.mine E.L a w.bytes.toNat && !s.saved a w.bytes.toNat then
      let last := a.plus (w.bytes - 1)
      let word (x : Vl) : UInt64 := match x with | .v _ c | .k c => c / 8
      logWord E N a
      if word last != word a then logWord E N last
    put_ E N [] w a x
    modSt fun σ => if E.tables then { (σ.put w a (some x)) with zero := [] } else σ

/-- `x` in the parameters of a node that is given `args`. -/
def unsub (args : Array Vl) (x : Vl) : Option Vl := match x with
  | .k c => some (.k c)
  | .v i c => (List.range args.size).findSome? fun p => match args[p]! with
    | .v j d => if i = j then some (.v p (c - d)) else none
    | .k _ => none

/-- The first jump to node `j`: its parameters stay where they are. -/
def propose (N : Near) (j : Nat) (args : Array Vl) : LM Entry := do
  let w ← get
  let cl := w.plan.claims[j]!
  let l := w.lo
  let live := List.range args.size
  let mut regs : Array (Option Vl) := Array.replicate 10 none
  let mut words : List (Nat × Vl) := []
  let mut taken : List Nat := []
  for p in live do
    match args[p]! with
    | .v i c =>
      match l.inReg (.v i c) (taken.contains ·) with
      | some r =>
        let d := match l.regs[r]! with | some (.v _ d) => d | _ => 0
        regs := regs.set! r (some (.v p (d - c))); taken := r :: taken
      | none =>
        match l.inWord (.v i c) (fun k => k < 2 || words.any (·.1 == k)) with
        | some k =>
          let d := match l.words[k]! with | some (.v _ d) => d | _ => 0
          words := (k, .v p (d - c)) :: words
        | none => pure ()
    | .k _ => pure ()
  -- the rest: a register that nobody needs, or a word
  for p in live do
    if !(regs.any (fun x => match x with | some (.v q _) => p == q | _ => false) || words.any fun x => match x.2 with | .v q _ => p == q | _ => false) then
      let r? := (List.range 10).find? fun r => (regs[r]!).isNone && !taken.contains r && N.idle l.regs[r]!
      match r? with
      | some r => regs := regs.set! r (some (.v p 0)); taken := r :: taken
      | none =>
        let had := words
        let some k := N.free l.words E.pool.size (fun k => had.any (·.1 == k)) | throw "no word for a parameter"
        words := (k, .v p 0) :: words
  -- constants that the node wants, in registers that are left
  let wanted := (E.wanted.getD j []).filter fun c => !regs.contains (some (.k c))
  for c in wanted do
    let left := (List.range 10).filter fun r => (regs[r]!).isNone && !taken.contains r && N.idle l.regs[r]!
    if left.length > 3 then
      let r := (left.find? fun r => l.regs[r]! == some (.k c)).getD left.head!
      regs := regs.set! r (some (.k c)); taken := r :: taken
  let τ := E.states[j]!
  let s := l.st
  let bnds := τ.bnds.filter fun b => match b.a with
    | .v p _ => p < args.size && match s.st.span ((Vl.sub args b.a)) with | some (lo, hi) => decide (b.lo.toNat ≤ lo ∧ hi ≤ b.hi.toNat) | none => false
    | _ => false
  let cells := if E.tables then τ.cells.filter fun c => match c.a with
      | .k a => s.st.find (.k a) c.w == some (c.x.sub args)
      | _ => false else []
  let logged := s.logged.filterMap fun b => unsub args b
  let top := match s.top with | .k a => max a cl.top | _ => cl.top
  let st : KSt := { pc := 0, regs := (regs.push (some (.k E.Y.fp))), frames := [], units := none, cells := cells ++ words.map (fun x => ⟨.k E.pool[x.1]!, .b8, x.2⟩), stale := E.mine, bnds, zero := [], n := args.size }
  let e : Entry := { regs, words, st := { st, top := if cl.moving then .v (args.size - 1) 0 else .k top, logged := logged.eraseDups } }
  modify fun w => { w with entries := w.entries.set! j (some e), dirty := w.dirty.push j }
  return e

/-- Bring everything where node `j` wants it. -/
def moveTo (N : Near) (e : Entry) (args : Array Vl) : LM Unit := do
  let wantW := e.words.map fun x => (x.1, x.2.sub args)
  let wantR := (List.range 10).filterMap fun r => (e.regs[r]!).map fun x => (r, x.sub args)
  let vars := (wantW.map (·.2) ++ wantR.map (·.2)).flatMap Vl.vars
  let rec words : List Nat → List (Nat × Vl) → LM Unit
    | _, [] => return
    | done, (k, x) :: rest => do
      let N' := { N with pinned := vars, held := k :: done }
      if ((← get).lo.words.getD k none) != some x then
        -- what is there now may be needed, by `x` itself too: into a register with it, and from here on the word is no place to find it
        let left := (x :: rest.map (·.2) ++ wantR.map (·.2)).flatMap Vl.vars
        let l := (← get).lo
        if let some (.v i c) := l.words.getD k none then
          if left.contains i && (l.inReg (.v i c)).isNone && (l.inWord (.v i c) (· == k)).isNone then
            let r ← grab E N' []
            emitI (.ldx .b8 r.toUInt8 10 (← wordOffset E k)); setR r (some (.v i c))
        setW k none
        match x with
        | .k c => match immOf c with
          | some i => emitI (.stImm .b8 10 (← wordOffset E k) i)
          | none => let r ← regOf E N' [] x; emitI (.stx .b8 10 r.toUInt8 (← wordOffset E k))
        | _ => let r ← regOf E N' [] x; emitI (.stx .b8 10 r.toUInt8 (← wordOffset E k))
        setW k (some x)
      words (k :: done) rest
  words [] wantW
  let held := wantW.map (·.1)
  -- registers: one whose content nobody else needs first
  let rec regs : Nat → List (Nat × Vl) → LM Unit
    | 0, _ => throw "moves"
    | _, [] => return
    | f + 1, todo => do
      let l := (← get).lo
      let todo := todo.filter fun (r, x) => l.regs[r]! != some x
      if todo.isEmpty then return
      let needed (r : Nat) : Bool := match l.regs[r]! with
        | some (.v i c) => todo.any (fun (s, x) => s != r && x.vars.contains i) && (l.inWord (.v i c)).isNone &&
            (l.inReg (.v i c) fun s => s == r || todo.any (·.1 == s)).isNone
        | _ => false
      match todo.find? fun (r, _) => !needed r with
      | some (r, x) =>
        match x with
        | .k c => loadConst r c
        | _ => place_ E { N with pinned := vars, held } (wantR.map (·.1)) r x
        regs f todo
      | none =>
        -- a ring: put one aside
        let (r, _) := todo.head!
        let k ← freeWord E { N with pinned := vars, held }
        emitI (.stx .b8 10 r.toUInt8 (← wordOffset E k)); setW k l.regs[r]!
        regs f todo
  regs 64 wantR

/-- Does what is known here satisfy what node `j` claims? If not, the claim is weakened for the next time. -/
def conform (j : Nat) (e : Entry) (args : Array Vl) : LM Unit := do
  let s := (← get).lo.st
  -- the claim is weakened at once, and what was written from it is written again
  let weaken (f : QSt → QSt) : LM Unit := modify fun w => { w with dirty := w.dirty.push j, entries := w.entries.modify j (·.map fun e => { e with st := f e.st }) }
  let logged := e.st.logged.filter fun b => s.logged.contains (b.sub args)
  if logged.length < e.st.logged.length then weaken fun r => { r with logged }
  let bnds := e.st.st.bnds.filter fun b => match s.st.span (b.a.sub args) with | some (lo, hi) => decide (b.lo.toNat ≤ lo ∧ hi ≤ b.hi.toNat) | none => false
  if bnds.length < e.st.st.bnds.length then weaken fun r => { r with st := { r.st with bnds } }
  let cells := e.st.st.cells.filter fun c => match c.a with | .k a => E.pool.contains a || s.st.find c.a c.w == some (c.x.sub args) | _ => true
  if cells.length < e.st.st.cells.length then weaken fun r => { r with st := { r.st with cells } }
  let move : LM Unit := modify fun w => { w with again := true, plan := { w.plan with claims := w.plan.claims.modify j fun c => { c with moving := true } } }
  match s.top, e.st.top with
  | .k a, .k b => if a > b then
      if (← get).plan.claims[j]!.raised ≥ 3 then move else
      weaken fun r => { r with top := .k a }
      modify fun w => { w with plan := { w.plan with claims := w.plan.claims.modify j fun c => { c with top := a, raised := c.raised + 1 } } }
  | _, .k _ => move
  | _, _ => pure ()

/-- The end of a tree. -/
def lowJump (N : Near) (node j : Nat) (args : Array Vl) : LM Unit := do
  let w ← get
  if w.plan.claims[j]!.moving then
    -- the last argument is for the place in the journal
    let p := w.plan
    let (q, p) := match p.ids[(node, N.pos)]? with
      | some q => (q, p)
      | none => let q := (match args.back? with | some (.k c) => c.toNat | _ => 0); (q, { p with ids := p.ids.insert (node, N.pos) q })
    set { w with plan := { p with tops := p.tops.insert (node, q) w.lo.st.top }, again := w.again || args.back? != some w.lo.st.top }
  else if let .v .. := w.lo.st.top then
    set { w with plan := { w.plan with claims := w.plan.claims.modify j fun c => { c with moving := true } }, again := true }
  match (← get).entries[j]! with
  | some e => conform E j e args; moveTo E N e args
  | none => let e ← propose E N j args; moveTo E N e args
  pen .goto

def nearOf (uses : Array (Array Nat)) (consts : Consts) (pos stop : Nat) : Near := { uses, consts, pos, stop }

/-- The code for the head of the tree. -/
def lowHead (N : Near) (node : Nat) : GTree → LM Unit
  | .op o _ => lowOp E N o
  | .miss => return
  | .br w32 c a b _ m => do
    match m, negate c with
    | .miss, some d => jumpIf E N d a b w32
    | _, _ => jumpIf E N c a b w32
  | .jump j args => do lowJump E { N with pinned := (← get).lo.st.top.vars ++ args.toList.flatMap Vl.vars } node j args
  | .done r u => do
    if !(match (← get).lo.st.st.span u with | some (_, h) => decide (h < 2 ^ 63) | none => false) then
      jumpIf E N .gt u (.k 0x7fffffff)
      modSt fun σ => σ.side false .gt u (.k 0x7fffffff) false
    put_ E N [] .b8 (.k E.Y.ret) r
    put_ E N [] .b8 (.k E.Y.units) u
    emitI (.alu64Imm .mov 0 1)
    pen .exit
  | .call h regs u _ args => do
    -- behind the call only the arguments of the jump are needed
    let n := (← get).lo.st.st.n
    let later := ((← get).lo.st.top.vars ++ args.toList.flatMap Vl.vars).filter (· < n)
    -- what the call writes to accounts goes to the journal first
    for q in (if E.Y.free then [] else (E.S.writes h).getD []) do
      let arg (r : Reg) : Vl := regs[r.toNat - 1]?.getD (.k 0)
      let range : Option (Vl × Nat) := match q with
        | .fixed r n => some (arg r, n)
        | .upTo r l => match arg l with | .k n => some (arg r, n.toNat) | _ => none
        | _ => none
      match range with
      | some (a, n) =>
        heapOnly E N a n
        let s := (← get).lo.st
        if !s.mine E.L a n && !s.saved a n then
          if n > 512 then throw "a call writes too much"
          let a0 := match a with | .v i c => Vl.v i (c - c % 8) | .k c => .k (c - c % 8)
          let m := n + (match a with | .v _ c | .k c => (c % 8).toNat)
          for i in List.range ((m + 7) / 8) do
            let b := a0.plus (8 * i).toUInt64
            if !(← get).lo.st.saved b 8 then logWord E N b
      | none =>
        let s := (← get).lo.st
        let mineAny := match q with | .upTo r _ => s.mine E.L (arg r) 1 | _ => false
        if !mineAny then throw "a call writes to an account, nobody knows how much"
    let l := (← get).lo
    -- the word of the units is overwritten
    match l.words.getD 0 none with
    | some (.v i c) =>
      if (later.contains i || regs.any (·.vars.contains i) || u.vars.contains i) && (l.inReg (.v i c)).isNone then let _ ← someReg E N [] (.v i c)
    | _ => pure ()
    let r ← match u with | .k _ => regOf E N [] u | _ => regOf E N [] u
    emitI (.stx .b8 10 r.toUInt8 (← wordOffset E 0))
    -- what was only in that word is in a register now, unless nobody needs it
    setW 0 (some u)
    -- `u` itself is gone behind the call: keep its variable elsewhere if it is needed
    let L' : Near := { N with pinned := later }
    let k := min 5 (E.S.args h)
    -- save what is needed behind the call and lies in an argument's register or in `r0`
    let rec args_ : Nat → List (Nat × Vl) → LM Unit
      | 0, _ => throw "arguments"
      | _, [] => return
      | f + 1, todo => do
        let l := (← get).lo
        let todo := todo.filter fun (r, x) => l.regs[r]! != some x
        if todo.isEmpty then return
        let N1 := { L' with pinned := later ++ todo.flatMap (·.2.vars), stop := 0 }
        let (r, x) := (todo.find? fun (r, _) => match l.regs[r]! with
          | some (.v i _) => !(todo.any fun (s, y) => s != r && y.vars.contains i)
          | _ => true).getD todo.head!
        vacate E N1 r
        match x with
        | .k c => loadConst r c
        | _ => place_ E N1 ((List.range k).map (· + 1)) r x
        args_ f todo
    args_ 32 ((List.range k).map fun i => (i + 1, regs[i]!))
    let N2 := { L' with stop := 0 }
    vacate E N2 0
    -- `u` lives in the word of the units only until the call
    if let .v i c := u then
      if later.contains i then
        let l := (← get).lo
        if (l.inReg (.v i c)).isNone && (l.inWord (.v i c) (· == 0)).isNone then
          -- not in `r0`, where the answer of the call will be
          let _ ← someReg E N2 (List.range (k + 1)) (.v i c)
    pen .call
    setW 0 (some (.v (n + 1) 0))
/-- **What to write next**, from the notes `s` and the rest `t` of the tree. -/
def penFor (uses : Array (Array (Array Nat))) (s : QSt) (t : GTree) (b : Spot) (w : LW) : List Pen × (Spot × Spot) × LW :=
  let N := nearOf (uses[b.node]!) (E.consts.getD b.node {}) b.pos b.stop
  let w := { w with pens := #[], lo := { regs := s.st.regs.extract 0 10, words := b.words, st := s } }
  match (lowHead E N b.node t).run w with
  | .error e => ([], (b, b), { w with why := w.why.push s!"node {b.node}: {e}" })
  | .ok ((), w) =>
    let words := w.lo.words
    let sides := match t with
      | .br _ _ _ _ y m =>
        let size := m.size
        let no : Spot := { b with words, pos := b.pos + 1, stop := b.pos + 1 + size }
        let yes : Spot := { b with words, pos := b.pos + 1 + size }
        -- the condition was turned round
        match m, y with | .miss, _ => (yes, yes) | _, _ => (no, yes)
      | .op .. => let o := { b with words, pos := b.pos + 1 }; (o, o)
      | _ => let o := { b with words }; (o, o)
    (w.pens.toList, sides, w)

end

/-! ## All of it -/

/-- What the graph itself touches of the stack. -/
def GTree.touch (S : CallSpec) : GTree → List (Nat × Nat)
  | .op o k => (match o with | .load w (.k c) | .store w (.k c) _ => [(c.toNat, c.toNat + w.bytes.toNat)] | _ => []) ++ k.touch S
  | .br _ _ _ _ y n => y.touch S ++ n.touch S
  | .call h regs _ _ _ =>
    let r (i : Reg) : Option UInt64 := match regs[i.toNat - 1]? with | some (.k c) => some c | _ => none
    ((S.reads h).getD [] ++ (S.writes h).getD []).flatMap fun q => match q with
      | .fixed a n => ((r a).map fun c => (c.toNat, c.toNat + n)).toList
      | .upTo a l => ((r a).map fun c => (c.toNat, c.toNat + (((r l).map (·.toNat)).getD 16384))).toList
      | .table a l => ((r a).map fun c => (c.toNat, c.toNat + 16 * (((r l).map (·.toNat)).getD 64))).toList
      | _ => []
  | _ => []

def GTree.hasCalls (p : UInt32 → Bool) : GTree → Bool
  | .op _ k => k.hasCalls p
  | .br _ _ _ _ y n => y.hasCalls p || n.hasCalls p
  | .call h .. => p h
  | _ => false

/-! ### Rounds -/

/-- **A graph's code**, written with its notes. -/
structure Lowered (ver : Version) (L : Lims) (S : CallSpec) (G : Graph) where
  lay : Lay
  script : Script ver L S lay
  why : Array String
  rounds : Nat
  graph : script.graph = G
  first : 0 < G.nodes.size → (script[0]?).map (·.2.notes) = some (startNotes L lay)

/-- Instructions of a node at most. -/
def codeFuel : Nat := 1000000

/-- The code of one node of a graph. -/
structure NodeCode (ver : Version) (L : Lims) (S : CallSpec) (Y : Lay) (G : Graph) where
  j : Nat
  code : Written ver L S Y (G.nodes.getD j .miss)

abbrev Codes (ver : Version) (E : LEnv) := Array (Option (NodeCode ver E.L E.S E.Y E.G))

/-- The code of node `j`, or code that gives up. -/
def codeOf {ver : Version} {L : Lims} {S : CallSpec} {Y : Lay} {G : Graph} (c₀ : Written ver L S Y (G.nodes.getD 0 .miss)) (W : Array (Option (NodeCode ver L S Y G))) :
    (j : Nat) → Written ver L S Y (G.nodes.getD j .miss)
  | 0 => c₀
  | j + 1 => match W.getD (j + 1) none with
    | some c => if h : c.j = j + 1 then h ▸ c.code else .none _
    | none => .none _

def scriptOf {ver : Version} {L : Lims} {S : CallSpec} {Y : Lay} {G : Graph} (c₀ : Written ver L S Y (G.nodes.getD 0 .miss)) (W : Array (Option (NodeCode ver L S Y G))) : Script ver L S Y :=
  Array.ofFn (n := G.nodes.size) fun j => ⟨G.nodes.getD j.1 .miss, codeOf c₀ W j.1⟩

theorem scriptOf_graph {ver : Version} {L : Lims} {S : CallSpec} {Y : Lay} {G : Graph} (c₀ : Written ver L S Y (G.nodes.getD 0 .miss)) (W : Array (Option (NodeCode ver L S Y G))) :
    (scriptOf c₀ W).graph = G := by
  unfold Script.graph scriptOf
  cases G with
  | mk nodes =>
    congr 1
    apply Array.ext
    · simp
    · intro i h1 h2; simp [Array.getD_eq_getD_getElem?, h2]

theorem make_notes {ver : Version} {L : Lims} {C : CallSpec} {Y : Lay} {α β : Type} {adv : QSt → GTree → β → α → List Pen × (β × β) × α} {n : Nat} {t : GTree} {b : β} {g : α} :
    (Written.make (ver := ver) (L := L) (C := C) (Y := Y) adv n (startNotes L Y) t b g).1.notes = startNotes L Y := by
  unfold Written.make; rw [dite_eq_left (startNotes_fit L Y)]

/-- Write all nodes that something jumps to, each when it is known where it finds its parameters. -/
def lowAll (ver : Version) (E : LEnv) (uses : Array (Array (Array Nat)))
    (fuel : Nat) (W : Codes ver E) (w : LW) : Codes ver E × LW :=
  -- Seed once for arbitrary input. Afterwards only propose and conform can
  -- make work available. Reinsert even the current node on a weakened back edge.
  let pending : Std.TreeSet Nat := Id.run do
    let mut ready : Std.TreeSet Nat := {}
    for j in [1:w.entries.size] do
      if w.entries[j]!.isSome && W[j]!.isNone then ready := ready.insert j
    return ready
  go fuel W w pending
where
  go : Nat → Codes ver E → LW → Std.TreeSet Nat → Codes ver E × LW
  | 0, W, w, _ => (W, w)
  | f + 1, W, w, pending =>
    let W := w.dirty.foldl (init := W) fun (W : Codes ver E) j => W.setIfInBounds j none
    let pending := w.dirty.foldl (init := pending) fun (todo : Std.TreeSet Nat) j =>
      if j != 0 && (w.entries.getD j none).isSome then todo.insert j else todo
    let w := { w with dirty := #[] }
    match pending.min? with
    | none => (W, w)
    | some j =>
      let e : Entry := (w.entries[j]!).get!
      let t := E.G.nodes.getD j .miss
      let ws := e.words.foldl (fun a (x : Nat × Vl) => putWord a x.1 (some x.2)) #[]
      let (c, w) := Written.make (ver := ver) (L := E.L) (C := E.S) (Y := E.Y) (penFor E uses) codeFuel e.st t { node := j, words := ws, pos := 0, stop := t.size } w
      go f (W.set! j (some ⟨j, c⟩)) w (pending.erase j)

/-- One round. -/
def lowRound (ver : Version) (E : LEnv) (uses : Array (Array (Array Nat))) (plan : Plan) (rounds : Nat) : Lowered ver E.L E.S E.G × Option Plan :=
  let firstWords : List (Nat × Vl) :=
    match E.L.entry with
    | some M =>
      if E.Y.fregs != 0 then
        (List.range M.frames.length).flatMap fun k =>
          let f := M.frames[k]!
          (List.range 4).filterMap fun j =>
            if !f.dead.contains j && (f.pins.getD j none).isNone then
              some (2 + 4 * k + j, .v (12 + 4 * k + j) 0)
            else none
      else []
    | none => []
  let firstWordsArr := firstWords.foldl (fun a x => putWord a x.1 (some x.2)) #[]
  let first : Entry := { regs := (startNotes E.L E.Y).st.regs.extract 0 10, words := firstWords, st := startNotes E.L E.Y }
  let w : LW := { entries := (Array.replicate E.G.nodes.size none).set! 0 (some first), plan, lo := { words := firstWordsArr, st := default } }
  let t := E.G.nodes.getD 0 .miss
  let r := Written.make (ver := ver) (L := E.L) (C := E.S) (Y := E.Y) (penFor E uses) codeFuel (startNotes E.L E.Y) t { node := 0, words := firstWordsArr, pos := 0, stop := t.size } w
  let q := lowAll ver E uses (16 * E.G.nodes.size + 1) (Array.replicate E.G.nodes.size none) r.2
  ({ lay := E.Y, script := scriptOf r.1 q.1, why := q.2.why, rounds, graph := scriptOf_graph .., first := fun h => by
      simp only [scriptOf, Array.getElem?_ofFn, h, ↓reduceDIte, Option.map_some, codeOf]
      exact congrArg some make_notes }, if q.2.again then some q.2.plan else none)

/-- Where the values of the nodes are read. The place in the journal is needed everywhere. -/
def usesOf (G : Graph) (hints : Array KSt) (extra : Array Bool) : Array (Array (Array Nat)) :=
  G.nodes.mapIdx fun j t =>
    let u := t.uses 0 #[]
    if extra.getD j false then
      let i := (hints[j]!).n
      (if u.size ≤ i then u ++ Array.replicate (i + 1 - u.size) #[] else u).set! i (Array.range t.size)
    else u

/-- How often a tree may write to the journal, on its longest way. -/
def GTree.logs (S : CallSpec) (L : Lims) : GTree → Nat
  | .op o k => k.logs S L + match o with | .store _ (.v ..) _ => 1 | .store w (.k c) _ => if L.own c.toNat w.bytes.toNat then 0 else 1 | _ => 0
  | .br _ _ _ _ y n => max (y.logs S L) (n.logs S L)
  | .call h _ _ _ _ => if ((S.writes h).getD []).isEmpty then 0 else 1
  | _ => 0

def GTree.nexts : GTree → List Nat
  | .op _ k => k.nexts
  | .br _ _ _ _ y n => y.nexts ++ n.nexts
  | .jump j _ | .call _ _ _ j _ => [j]
  | _ => []

/-- Nodes where the journal is not always equally far: how far it is there keeps growing. -/
def Graph.moving (G : Graph) (S : CallSpec) (L : Lims) : Array Bool := Id.run do
  let logs := G.nodes.map (·.logs S L)
  let nexts := G.nodes.map (·.nexts)
  let mut far := Array.replicate G.nodes.size 0
  let mut grown := Array.replicate G.nodes.size 0
  let mut go := true
  for _ in List.range 12 do
    if !go then break
    go := false
    for j in List.range G.nodes.size do
      let d := far[j]! + logs[j]!
      for i in nexts[j]! do if d > far[i]! then far := far.set! i d; grown := grown.set! i (grown[i]! + 1); go := true
  -- whoever still grows, and all behind
  let mut out := Array.replicate G.nodes.size false
  if go then
    let mut todo := (List.range G.nodes.size).filter fun j => grown[j]! > 6
    for _ in List.range (8 * G.nodes.size + 8) do
      match todo with
      | [] => break
      | j :: l =>
        todo := l
        if !out[j]! then
          out := out.set! j true
          todo := nexts[j]! ++ todo
  return out

/-- What every node can get to. -/
def Graph.reach (G : Graph) : Array (Array Bool) :=
  let nexts := G.nodes.map (·.nexts)
  (Array.range G.nodes.size).map fun j => Id.run do
    let mut seen := Array.replicate G.nodes.size false
    let mut todo := nexts[j]!
    for _ in List.range (4 * G.nodes.size + 4) do
      match todo with
      | [] => break
      | i :: l =>
        todo := l
        if !seen.getD i true then seen := seen.set! i true; todo := nexts[i]! ++ todo
    return seen

/-- Constants worth a register at the start of a node: at the head of a loop those of the whole loop, else its own. -/
def Graph.wanted (G : Graph) (consts : Array Consts) : Array (List UInt64) :=
  if G.nodes.size > 600 then #[] else
  let R := G.reach
  (Array.range G.nodes.size).map fun j =>
    if !(R[j]!)[j]! then [] else
    let all := (List.range G.nodes.size).foldl (init := ({} : Std.HashMap UInt64 Nat)) fun m i =>
      if i = j || ((R[j]!)[i]! && (R[i]!)[j]!) then (consts[i]!).fold (fun m c ps => m.insert c (m.getD c 0 + ps.size)) m else m
    ((all.toArray.qsort fun a b => a.2 > b.2 || (a.2 = b.2 && a.1 < b.1)).toList.take 3).map (·.1)

/-- The jumps of a tree: where they are, and to which nodes. -/
def GTree.jumps : GTree → Nat → List (Nat × Nat)
  | .op _ k, p => k.jumps (p + 1)
  | .br _ _ _ _ y n, p => n.jumps (p + 1) ++ y.jumps (p + 1 + n.size)
  | .jump j _, p => [(p, j)]
  | _, _ => []

/-- Equal uses matter for ranking in `wanted`, but only distinct positions
    matter for next-use queries. Merge sort bounds work even on many equal keys. -/
private def orderedUses (ps : Array Nat) : Array Nat :=
  ps.mergeSort.foldl (init := #[]) fun acc p =>
    if acc.back? == some p then acc else acc.push p

/-- What the next node wants is of use at the jump to it. Finish each
    schedule once, after all jumps have contributed their positions. -/
def Graph.onward (G : Graph) (consts : Array Consts) (wanted : Array (List UInt64)) : Array Consts :=
  if wanted.isEmpty then consts else
  consts.mapIdx fun i m =>
    let all := (G.nodes[i]!.jumps 0).foldl (init := m) fun m (p, j) =>
      (wanted.getD j []).foldl (init := m) fun m c => addUse m c p
    all.map fun _ ps => orderedUses ps

/-- What the caller has: a graph for every plan. -/
abbrev Shapes := Array Bool → (Nat → Nat → Vl) → Graph

/-- The code of one of the graphs. -/
structure Coded (ver : Version) (L : Lims) (S : CallSpec) (G : Shapes) where
  extra : Array Bool
  ghost : Nat → Nat → Vl
  code : Lowered ver L S (G extra ghost)
  /-- Words that the code may use for itself, for whoever wants to look. -/
  pool : Array UInt64
  mine : List (Nat × Nat)

def lowRounds (ver : Version) (L : Lims) (S : CallSpec) (G : Shapes) (env : (H : Graph) → LEnv) (henv : ∀ H, (env H).L = L ∧ (env H).S = S ∧ (env H).G = H) (hints : Array KSt) :
    Nat → Plan → Nat → Coded ver L S G
  | f, plan, r =>
    let H := G plan.extra plan.ghost
    let q := lowRound ver (env H) (usesOf H hints plan.extra) plan r
    let done : Coded ver L S G := ⟨plan.extra, plan.ghost, by have h := henv H; rw [← h.1, ← h.2.1, show G plan.extra plan.ghost = (env H).G from h.2.2.symm]; exact q.1, (env H).pool, (env H).mine⟩
    match f, q.2 with
    | f + 1, some plan => lowRounds ver L S G env henv hints f plan (r + 1)
    | _, _ => done

/-- Loads and stores at constant addresses from `lo` up to `hi`. -/
def GTree.within (lo hi : Nat) : GTree → Nat
  | .op o k => (match o with | .load _ (.k c) | .store _ (.k c) _ => if lo ≤ c.toNat && c.toNat < hi then 1 else 0 | _ => 0) + k.within lo hi
  | .br _ _ _ _ y n => y.within lo hi + n.within lo hi
  | _ => 0

/-- **A graph's code.** `roams`: where on the stack addresses may be that the graph only has a bound for; `hints`: bounds and known words at the nodes. -/
def lowerKind (ver : Version) (L : Lims) (S : CallSpec) (Gs : Shapes) (hints : Array KSt) (roams : List (Nat × Nat)) : Except String (Coded ver L S Gs) := do
  let G := Gs #[] fun _ _ => .k 0
  let touched := roams ++ G.nodes.toList.flatMap (·.touch S)
  -- calls that may look at anything: the host has a copy of the accounts then, and there is no journal
  let free := G.nodes.any (·.hasCalls fun h => (S.reads h).isNone)
  let base := 0x200000000
  if L.stack < 32768 then throw "no room on the stack"
  let tables := G.nodes.any (·.hasCalls fun h => ((S.reads h).getD []).any fun q => match q with | .slices .. => true | _ => false)
  -- one range for all that the code keeps: the journal, then the words. `r10` reaches 32 KiB down: all of the stack that is in use, if there is no more of it
  let nFrameWords := match L.entry with | some E => if E.hasDynFrames then 4 * E.frames.length else 0 | none => 0
  let code (start pairs words : Nat) : Coded ver L S Gs :=
    let size := 16 * pairs + 8 * words
    let pool := (Array.range words).map fun i => (start + 16 * pairs + 8 * i).toUInt64
    let mine := [(start, start + size)]
    let fregs := if nFrameWords > 0 && 2 + nFrameWords ≤ words then pool[2]! else 0
    let Y : Lay := { units := pool[0]!, ret := pool[1]!, jnl := start.toUInt64, pairs, free, own := mine, fp := (max (base + 32768) (start + size)).toUInt64, fregs }
    lowRounds ver L S Gs (fun G => let consts := G.nodes.map fun t => t.consts 0 {}; let wanted := G.wanted consts; { L, S, G, states := hints, Y, pool, mine, tables, consts := G.onward consts wanted, wanted }) (fun _ => ⟨rfl, rfl, rfl⟩) hints 8 { claims := (G.moving S L).map fun m => { moving := m && !free } } 1
  let clear (a size : Nat) : Bool := !touched.any fun s => decide (s.1 < a + size ∧ a < s.2)
  let pairs := if free then 1 else 128
  let hiWords := max 256 (2 + nFrameWords + 32)
  let size := 16 * pairs + 8 * hiWords
  -- as low as the graph leaves a range
  let start := (touched.map fun s => (s.2 + 63) / 64 * 64).foldl (init := base + L.stack) fun m a => if base ≤ a && a < m && clear a size then a else m
  let start := if clear base size then base else start
  -- Machine code reaches the frame below `r10` in one instruction and everything else by a look at the regions. Where the code's words lie above the program's
  -- first frames, those frames are out of reach: fewer words at the bottom of the stack, where there is room for them, and both are in the frame.
  let low := if start = base then none else [(pairs, 128), (min pairs 64, 128), (min pairs 64, 64)].find? fun q => 2 + nFrameWords + 16 ≤ q.2 && clear base (16 * q.1 + 8 * q.2)
  let reach (top : Nat) : Nat := G.nodes.foldl (fun n t => n + t.within (top - 32768) top) 0
  match low with
  | some (p, w) =>
    if start + size ≤ base + L.stack && reach (max (base + 32768) (start + size)) ≥ reach (base + 32768) then return code start pairs hiWords
    let l := code base p w
    if l.code.why.isEmpty || start + size > base + L.stack then return l
    let h := code start pairs hiWords
    return if l.code.why.size ≤ h.code.why.size then l else h
  | none => if start + size > base + L.stack then throw "no room on the stack" else return code start pairs hiWords

end Trjitt.Decompile.Kind
