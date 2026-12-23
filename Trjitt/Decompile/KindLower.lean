-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCode

/-!
# Writing the code of a merged graph

`lowerKind` writes a graph as one sBPF program for version 0, and the notes that `codeOk` wants. Nothing here is trusted.

The registers `r0 .. r9` hold values of the graph; what does not fit goes to words of the stack that the graph does not touch. The first jump that
is written to a node decides where the node finds its parameters: where they are just then. The others move them there. Of two sides of a branch the
one behind it is written first, the other later.

What has to hold at a node is only known when all jumps to it are written: how far the journal is, what is in it, bounds, known words of memory. The
first jump proposes, and where another one can not keep to it the claim is weakened and all is written again (`Claim`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-! ## Encoding -/

def pushSlot (b : ByteArray) (opc : UInt8) (dst src : UInt8) (off : Int16) (imm : UInt32) : ByteArray :=
  let o := off.toUInt16
  let b := (((b.push opc).push (dst ||| (src <<< 4))).push o.toUInt8).push (o >>> 8).toUInt8
  (((b.push imm.toUInt8).push (imm >>> 8).toUInt8).push (imm >>> 16).toUInt8).push (imm >>> 24).toUInt8

def aluCode : AluOp → UInt8
  | .add => 0x00 | .sub => 0x10 | .mul => 0x20 | .div => 0x30 | .or => 0x40 | .and => 0x50 | .lsh => 0x60 | .rsh => 0x70
  | .neg => 0x80 | .mod => 0x90 | .xor => 0xa0 | .mov => 0xb0 | .arsh => 0xc0 | _ => 0xf0

def jccCode : JmpCond → UInt8
  | .eq => 0x10 | .gt => 0x20 | .ge => 0x30 | .set => 0x40 | .ne => 0x50 | .sgt => 0x60 | .sge => 0x70 | .lt => 0xa0 | .le => 0xb0 | .slt => 0xc0 | .sle => 0xd0

def widthCode : MemWidth → UInt8
  | .b4 => 0x00 | .b2 => 0x08 | .b1 => 0x10 | .b8 => 0x18

/-- An instruction for version 0 or 3. -/
def pushCode (b : ByteArray) : Insn → ByteArray
  | .alu64Imm op d imm => pushSlot b (0x07 ||| aluCode op) d 0 0 imm.toUInt32
  | .alu64Reg op d s => pushSlot b (0x0f ||| aluCode op) d s 0 0
  | .alu32Imm op d imm => pushSlot b (0x04 ||| aluCode op) d 0 0 imm.toUInt32
  | .alu32Reg op d s => pushSlot b (0x0c ||| aluCode op) d s 0 0
  | .endian k d => match k with
    | .be16 => pushSlot b 0xdc d 0 0 16 | .be32 => pushSlot b 0xdc d 0 0 32 | .be64 => pushSlot b 0xdc d 0 0 64
    | .le16 => pushSlot b 0xd4 d 0 0 16 | .le32 => pushSlot b 0xd4 d 0 0 32 | .le64 => pushSlot b 0xd4 d 0 0 64
  | .lddw d v => pushSlot (pushSlot b 0x18 d 0 0 v.toUInt32) 0 0 0 0 (v >>> 32).toUInt32
  | .ldx w d s off => pushSlot b (0x61 ||| widthCode w) d s off 0
  | .stx w d s off => pushSlot b (0x63 ||| widthCode w) d s off 0
  | .stImm w d off imm => pushSlot b (0x62 ||| widthCode w) d 0 off imm.toUInt32
  | .ja off => pushSlot b 0x05 0 0 off 0
  | .jcc64Imm c d off imm => pushSlot b (0x05 ||| jccCode c) d 0 off imm.toUInt32
  | .jcc64Reg c d s off => pushSlot b (0x0d ||| jccCode c) d s off 0
  -- from version 3 on
  | .jcc32Imm c d off imm => pushSlot b (0x06 ||| jccCode c) d 0 off imm.toUInt32
  | .jcc32Reg c d s off => pushSlot b (0x0e ||| jccCode c) d s off 0
  | .callSyscall h => pushSlot b 0x85 0 0 0 h
  | .exit => pushSlot b 0x95 0 0 0 0
  | _ => b

def immOf (c : UInt64) : Option Int32 := let i := Int32.ofUInt32 c.toUInt32; if sext32To64 i = c then some i else none

/-- `a - b` as an offset of an instruction. -/
def near (a b : UInt64) : Option Int16 :=
  let i := Int16.ofInt (Int64.ofUInt64 (a - b)).toInt
  if offV i = a - b then some i else none

/-! ## The graph in one line -/

/-- Reads of a tree by position: operations are counted in the order a tree is written out. -/
def GTree.size : GTree → Nat
  | .op _ k => 1 + k.size
  | .br _ _ _ _ y n => 1 + n.size + y.size
  | _ => 1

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

/-! ## The writer's state -/

/-- What the first jump to a node claimed, or what is left of that. -/
structure Claim where
  top : UInt64 := 0
  noLog : List Vl := []
  noBnd : List Nat := []
  noCell : List UInt64 := []
  raised : Nat := 0
  /-- How far the journal is differs from time to time: it is the last parameter. -/
  moving : Bool := false
  deriving Inhabited

/-- Where a node finds things. -/
structure Entry where
  regs : Array (Option Vl)
  /-- Words of the stack, by number in the pool, and what they hold. -/
  words : List (Nat × Vl)
  st : QSt
  label : Nat
  deriving Inhabited

inductive Item where
  | insn (i : Insn)
  | jcc (i : Insn) (label : Nat)
  | goto (label : Nat)
  | label (l : Nat)
  deriving Inhabited

/-- The state in a tree. -/
structure Lo where
  regs : Array (Option Vl) := Array.replicate 10 none
  words : Array (Option Vl)
  st : QSt
  deriving Inhabited

structure LW where
  items : Array Item := #[]
  labels : Nat := 1
  entries : Array (Option Entry)
  /-- Nodes to write, and sides of branches. -/
  todo : List (Nat × Nat × Lo × GTree × Nat × Nat) := []
  written : Array Bool
  claims : Array Claim
  again : Bool := false
  lo : Lo
  /-- How far the journal is at the end of a tree, by node and position. -/
  tops : Std.HashMap (Nat × Nat) Vl := {}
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

abbrev LM := StateT LW (Except String)

def r10 : UInt64 := 0x200001000

section
variable (E : LEnv)

def emitI (i : Insn) : LM Unit := modify fun w => { w with items := w.items.push (.insn i) }
def item (i : Item) : LM Unit := modify fun w => { w with items := w.items.push i }
def newLabel : LM Nat := do let w ← get; set { w with labels := w.labels + 1 }; return w.labels
def modLo (f : Lo → Lo) : LM Unit := modify fun w => { w with lo := f w.lo }
def setR (r : Nat) (x : Option Vl) : LM Unit := modLo fun l => { l with regs := l.regs.setIfInBounds r x }
def setW (j : Nat) (x : Option Vl) : LM Unit := modLo fun l => { l with words := l.words.setIfInBounds j x }

/-- What is needed from here on: the uses in this tree, where we are, and where it ends. -/
structure Near where
  uses : Array (Array Nat)
  pos : Nat
  stop : Nat
  /-- Needed at any rate. -/
  pinned : List Nat := []

def Near.next (N : Near) (i : Nat) : Option Nat :=
  if N.pinned.contains i then some N.pos else match (N.uses.getD i #[]).find? (N.pos ≤ ·) with
    | some p => if p < N.stop then some p else none
    | none => none

def sameBase : Vl → Vl → Bool
  | .v i _, .v j _ => i == j
  | _, _ => false

/-- The place holds the variable of `x`, moved by some constant. -/
def holds (y : Option Vl) (x : Vl) : Bool := match y with | some y => sameBase y x | none => false

def Lo.inReg (l : Lo) (x : Vl) (skip : Nat → Bool := fun _ => false) : Option Nat := (List.range 10).find? fun r => !skip r && holds l.regs[r]! x
def Lo.inWord (l : Lo) (x : Vl) (skip : Nat → Bool := fun _ => false) : Option Nat := (List.range l.words.size).find? fun k => !skip k && holds l.words[k]! x

def Near.idle (N : Near) (y : Option Vl) : Bool := match y with | some (.v i _) => (N.next i).isNone | _ => true

/-- A word that nobody needs. -/
def freeWord (N : Near) : LM Nat := do
  let ws := (← get).lo.words
  match (List.range (ws.size - 2)).find? fun j => match ws[j + 2]! with | none => true | some (.k _) => true | some (.v i _) => (N.next i).isNone with
  | some j => return j + 2
  | none => throw "no word is free"

/-- The address of a word of the pool is near `r10`, or it is not used. -/
def wordOffset (j : Nat) : LM Int16 := match near E.pool[j]! r10 with | some o => return o | none => throw "a word is far"

/-- Before register `r` gets something else: keep what is needed. -/
def vacate (N : Near) (r : Nat) : LM Unit := do
  let l := (← get).lo
  if let some (.v i c) := l.regs[r]! then
    if (N.next i).isSome then
      let elsewhere := (l.inReg (.v i c) (· == r)).isSome || (l.inWord (.v i c)).isSome
      if !elsewhere then
        let j ← freeWord N
        emitI (.stx .b8 10 r.toUInt8 (← wordOffset E j))
        setW j (some (.v i c))
  setR r none

/-- A register for something new. -/
def grab (N : Near) (keep : List Nat) : LM Nat := do
  let l := (← get).lo
  let cost (r : Nat) : Nat := match l.regs[r]! with
    | none => 1000000000
    | some (.k _) => 900000000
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
  return (List.range 10).find? fun r => match l.regs[r]! with | some x => p x | none => false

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
      let some k := l.inWord x | throw "a value is lost"
      emitI (.ldx .b8 r.toUInt8 10 (← wordOffset E k)); setR r l.words[k]!
  let d := offset (← get).lo.regs[r]!
  if d != 0 then match immOf d with
    | some i => emitI (.alu64Imm .add r.toUInt8 i)
    | none =>
      let t ← grab E N (r :: keep)
      emitI (.lddw t.toUInt8 d); setR t (some (.k d))
      emitI (.alu64Reg .add r.toUInt8 t.toUInt8)
  setR r (some x)

/-- Add a constant to a register that may be changed. -/
def addTo (N : Near) (keep : List Nat) (r : Nat) (d : UInt64) : LM Unit := do
  if d = 0 then return
  let some x := (← get).lo.regs[r]! | throw "add"
  match immOf d with
  | some i => emitI (.alu64Imm .add r.toUInt8 i)
  | none =>
    let t ← grab E N (r :: keep)
    emitI (.lddw t.toUInt8 d); setR t (some (.k d))
    emitI (.alu64Reg .add r.toUInt8 t.toUInt8)
  setR r (some (x.plus d))

/-- A register that holds a value of the variable of `x`, moved by some constant. -/
def someReg (N : Near) (keep : List Nat) (x : Vl) : LM Nat := do
  if let some r ← findR (sameBase x) then return r
  let l := (← get).lo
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
    if !keep.contains r && ((after.next i).isNone || copy || (!own && have_ != c)) then
      addTo E N keep r (c - have_)
      return r
    let d ← grab E N (r :: keep)
    emitI (.alu64Reg .mov d.toUInt8 r.toUInt8)
    setR d (l.regs[r]!)
    addTo E N (r :: keep) d (c - have_)
    return d

/-- A register and an offset that make the address `a`. -/
def address (N : Near) (keep : List Nat) (a : Vl) : LM (Nat × Int16) := do
  match a with
  | .k c =>
    if let some o := near c r10 then return (10, o)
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

def missLabel : Nat := 0

/-- `if c a b goto label`, with a constant on the right. -/
def jumpIf (N : Near) (c : JmpCond) (a b : Vl) (label : Nat) : LM Unit := do
  let (c, a, b) := match a, b with | .k _, .v .. => (swapped c, b, a) | _, _ => (c, a, b)
  let r ← regOf E N [] a
  match b with
  | .k x => match immOf x with
    | some i => item (.jcc (.jcc64Imm c r.toUInt8 0 i) label)
    | none => let s ← regOf E N [r] b; item (.jcc (.jcc64Reg c r.toUInt8 s.toUInt8 0) label)
  | _ => let s ← regOf E N [r] b; item (.jcc (.jcc64Reg c r.toUInt8 s.toUInt8 0) label)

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
      jumpIf E N .gt x (.k n) missLabel
      modSt fun σ => σ.side false .gt x (.k n) false
  let b ← regOf E N [] a0
  let (t, o) ← address E N [b] s.top
  let (t', o') ← address E N [b, t] (s.top.plus 8)
  let d ← grab E N [b, t, t']
  emitI (.ldx .b8 d.toUInt8 b.toUInt8 0)
  emitI (.stx .b8 t'.toUInt8 d.toUInt8 o')
  emitI (.stx .b8 t.toUInt8 b.toUInt8 o)
  modLo fun l => { l with st := { l.st with top := l.st.top.plus 16, logged := a0 :: l.st.logged } }

/-- A heap address that is only known to be in its region: ask, then the `n` bytes need no journal. -/
def heapOnly (N : Near) (a : Vl) (n : Nat) : LM Unit := do
  let s := (← get).lo.st
  if let some (l, h) := s.st.span a then
    if 0x300000000 ≤ l && h < 0x400000000 && !s.mine E.L a n && n ≤ E.L.heap then
      let x := a.plus (0 - 0x300000000)
      let m := (E.L.heap - n).toUInt64
      jumpIf E N .gt x (.k m) missLabel
      modSt fun σ => σ.side false .gt x (.k m) false

def lowOp (N : Near) (o : GOp) : LM Unit := do
  let n := (← get).lo.st.st.n
  let dead := (N.next n).isNone
  let after : Near := { N with pos := N.pos + 1 }
  match o with
  | .alu w32 _ op a b =>
    let grown (σ : KSt) : KSt := σ.gain w32 op a b
    if dead && calm op then modSt grown; return
    if op = .mov then
      let r ← regOf E N [] b
      let d ← match b with
        | .v i _ => if (after.next i).isNone then pure r else grab E N [r]
        | _ => grab E N [r]
      emitI (if w32 then .alu32Reg .mov d.toUInt8 r.toUInt8 else .alu64Reg .mov d.toUInt8 r.toUInt8)
      modSt grown
      setR d (some (.v n 0))
      return
    -- the operand that dies, or the constant, on the side where it helps
    let gone (x : Vl) : Bool := match x with | .v i _ => (after.next i).isNone | _ => false
    let (a, b) := if commutes op && (match a, b with | .k _, .v .. => true | .v .., .v .. => gone b && !gone a | _, _ => false) then (b, a) else (a, b)
    match b with
    | .k c => if let some i := immOf c then
        let d ← regOf E N [] a true
        emitI (if w32 then .alu32Imm op d.toUInt8 i else .alu64Imm op d.toUInt8 i)
        modSt grown
        setR d (some (.v n 0))
        return
    | _ => pure ()
    let s ← regOf E N [] b
    let d ← regOf E N [s] a true
    if d = s then throw "one register for both"
    emitI (if w32 then .alu32Reg op d.toUInt8 s.toUInt8 else .alu64Reg op d.toUInt8 s.toUInt8)
    modSt grown
    setR d (some (.v n 0))
  | .endian e a =>
    if dead then modSt fun σ => { σ with n := σ.n + 1 }; return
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
    if !s.mine E.L a w.bytes.toNat && !s.saved a w.bytes.toNat then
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
  let cl := w.claims[j]!
  let l := w.lo
  let live := (List.range args.size).filter fun p => p + 1 < args.size || cl.moving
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
        let some k := (List.range (l.words.size - 2)).find? fun k => !(words.any (·.1 == k + 2)) && N.idle l.words[k + 2]! | throw "no word for a parameter"
        words := (k + 2, .v p 0) :: words
  let τ := E.states[j]!
  let s := l.st
  let bnds := τ.bnds.filter fun b => match b.a with
    | .v p _ => p < args.size && !cl.noBnd.contains p && match s.st.span ((Vl.sub args b.a)) with | some (lo, hi) => decide (b.lo.toNat ≤ lo ∧ hi ≤ b.hi.toNat) | none => false
    | _ => false
  let cells := if E.tables then τ.cells.filter fun c => match c.a with
      | .k a => !cl.noCell.contains a && s.st.find (.k a) c.w == some (c.x.sub args)
      | _ => false else []
  let logged := s.logged.filterMap fun b => (unsub args b).bind fun x => if cl.noLog.contains x then none else some x
  let top := match s.top with | .k a => max a cl.top | _ => cl.top
  if !cl.moving then if let .v .. := s.top then modify fun w => { w with again := true, claims := w.claims.modify j fun c => { c with moving := true } }
  let label ← newLabel
  let st : KSt := { pc := 0, regs := (regs.push (some (.k r10))), frames := [], units := none, cells := cells ++ words.map (fun x => ⟨.k E.pool[x.1]!, .b8, x.2⟩), stale := E.mine, bnds, zero := [], n := args.size }
  let e : Entry := { regs, words, label, st := { st, top := if cl.moving then .v (args.size - 1) 0 else .k top, logged := logged.eraseDups } }
  modify fun w => { w with entries := w.entries.set! j (some e) }
  return e

/-- Bring everything where node `j` wants it. -/
def moveTo (N : Near) (e : Entry) (args : Array Vl) : LM Unit := do
  let wantW := e.words.map fun x => (x.1, x.2.sub args)
  let wantR := (List.range 10).filterMap fun r => (e.regs[r]!).map fun x => (r, x.sub args)
  let vars := (wantW.map (·.2) ++ wantR.map (·.2)).flatMap Vl.vars
  let rec words : List (Nat × Vl) → LM Unit
    | [] => return
    | (k, x) :: rest => do
      if (← get).lo.words[k]! != some x then
        -- what is there now may be needed
        let left := (rest.map (·.2) ++ wantR.map (·.2)).flatMap Vl.vars
        let l := (← get).lo
        if let some (.v i c) := l.words[k]! then
          if left.contains i && (l.inReg (.v i c)).isNone then
            let r ← grab E { N with pinned := vars } []
            emitI (.ldx .b8 r.toUInt8 10 (← wordOffset E k)); setR r (some (.v i c))
        let N' := { N with pinned := vars }
        match x with
        | .k c => match immOf c with
          | some i => emitI (.stImm .b8 10 (← wordOffset E k) i)
          | none => let r ← regOf E N' [] x; emitI (.stx .b8 10 r.toUInt8 (← wordOffset E k))
        | _ => let r ← regOf E N' [] x; emitI (.stx .b8 10 r.toUInt8 (← wordOffset E k))
        setW k (some x)
      words rest
  words wantW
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
        | _ => place_ E { N with pinned := vars } (wantR.map (·.1)) r x
        regs f todo
      | none =>
        -- a ring: put one aside
        let (r, _) := todo.head!
        let k ← freeWord { N with pinned := vars }
        emitI (.stx .b8 10 r.toUInt8 (← wordOffset E k)); setW k l.regs[r]!
        regs f todo
  regs 64 wantR

/-- Does what is known here satisfy what node `j` claims? If not, the claim is weakened for the next time. -/
def conform (j : Nat) (e : Entry) (args : Array Vl) : LM Unit := do
  let s := (← get).lo.st
  let weaken (f : Claim → Claim) : LM Unit := modify fun w => { w with again := true, claims := w.claims.modify j f }
  for b in e.st.logged do if !s.logged.contains (b.sub args) then weaken fun c => { c with noLog := b :: c.noLog }
  for b in e.st.st.bnds do
    let ok := match s.st.span (b.a.sub args) with | some (lo, hi) => decide (b.lo.toNat ≤ lo ∧ hi ≤ b.hi.toNat) | none => false
    if !ok then weaken fun c => { c with noBnd := b.a.vars ++ c.noBnd }
  for c in e.st.st.cells do
    if let .k a := c.a then if !E.pool.contains a && s.st.find c.a c.w != some (c.x.sub args) then weaken fun cl => { cl with noCell := a :: cl.noCell }
  match s.top, e.st.top with
  | .k a, .k b => if a > b then weaken fun c => { c with top := a, raised := c.raised + 1, moving := c.raised ≥ 3 }
  | _, .k _ => weaken fun c => { c with moving := true }
  | _, _ => pure ()

/-- The end of a tree: `node`, and the position in it. -/
def lowJump (N : Near) (node pos j : Nat) (args : Array Vl) : LM Unit := do
  let w ← get
  let moving := w.claims[j]!.moving
  let top := w.lo.st.top
  let args := if moving then args.set! (args.size - 1) top else args
  if moving then set { w with tops := w.tops.insert (node, pos) top }
  -- at least one instruction for every node
  if let some (.label l) := w.items.back? then if (w.entries[node]!).any (·.label == l) then emitI (.ja 0)
  match (← get).entries[j]! with
  | some e =>
    conform E j e args
    moveTo E N e args
    item (.goto e.label)
  | none =>
    let e ← propose E N j args
    moveTo E N e args
    item (.goto e.label)

def nearOf (uses : Array (Array Nat)) (pos stop : Nat) : Near := { uses, pos, stop }

/-- Write a tree from position `pos` on; sides of branches go to `todo`. -/
def lowTree (node : Nat) (uses : Array (Array Nat)) : GTree → Nat → Nat → LM Unit
  | .op o k, p, q => do lowOp E (nearOf uses p q) o; lowTree node uses k (p + 1) q
  | .miss, _, _ => item (.goto missLabel)
  | .br w32 c a b y n, p, q => do
    let N := nearOf uses p q
    let size := n.size
    if w32 then
      -- as the graph has it
      let r ← regOf E N [] a
      let jump ← match b with
        | .k x => match immOf x with
          | some i => pure (Insn.jcc32Imm c r.toUInt8 0 i)
          | none => do let s ← regOf E N [r] b; pure (.jcc32Reg c r.toUInt8 s.toUInt8 0)
        | _ => do let s ← regOf E N [r] b; pure (.jcc32Reg c r.toUInt8 s.toUInt8 0)
      match y with
      | .miss => item (.jcc jump missLabel)
      | y =>
        let l ← newLabel
        item (.jcc jump l)
        let here := (← get).lo
        modify fun w => { w with todo := w.todo ++ [(node, l, here, y, p + 1 + size, q)] }
      lowTree node uses n (p + 1) (p + 1 + size)
    else
    let side (yes : Bool) : LM Unit := modSt fun σ => σ.side false c a b yes
    match y, n with
    | .miss, n => do jumpIf E N c a b missLabel; side false; lowTree node uses n (p + 1) (p + 1 + size)
    | y, .miss => match negate c with
      | some d => do jumpIf E N d a b missLabel; side true; lowTree node uses y (p + 1 + size) q
      | none => do
        let l ← newLabel
        jumpIf E N c a b l
        item (.goto missLabel); item (.label l); side true
        lowTree node uses y (p + 1 + size) q
    | y, n => do
      let l ← newLabel
      jumpIf E N c a b l
      let here := (← get).lo
      side true
      let there := (← get).lo
      modify fun w => { w with todo := w.todo ++ [(node, l, there, y, p + 1 + size, q)], lo := here }
      side false
      lowTree node uses n (p + 1) (p + 1 + size)
  | .jump j args, p, q => lowJump E (nearOf uses p q) node p j args
  | .done r u, p, q => do
    let N := nearOf uses p q
    if !(match (← get).lo.st.st.span u with | some (_, h) => decide (h < 2 ^ 63) | none => false) then
      jumpIf E N .gt u (.k 0x7fffffff) missLabel
      modSt fun σ => σ.side false .gt u (.k 0x7fffffff) false
    put_ E N [] .b8 (.k E.Y.ret) r
    put_ E N [] .b8 (.k E.Y.units) u
    emitI (.alu64Imm .mov 0 1)
    emitI .exit
  | .call h regs u j args, p, q => do
    -- behind the call only the arguments of the jump are needed
    let n := (← get).lo.st.st.n
    let later := ((← get).lo.st.top.vars ++ args.toList.flatMap Vl.vars).filter (· < n)
    let N : Near := { uses, pos := p, stop := q }
    -- what the call writes to accounts goes to the journal first
    let q' := q
    for q in (E.S.writes h).getD [] do
      let arg (r : Reg) : Vl := regs[r.toNat - 1]?.getD (.k 0)
      let range : Option (Vl × Nat) := match q with
        | .fixed r n => some (arg r, n)
        | .upTo r l => match arg l with | .k n => some (arg r, n.toNat) | _ => none
        | _ => none
      match range with
      | some (a, n) =>
        heapOnly E { uses, pos := p, stop := q' } a n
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
    match l.words[0]! with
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
          let r ← someReg E N2 ((List.range k).map (· + 1)) (.v i c)
          let _ := r
    emitI (.callSyscall h)
    modLo fun l => { l with st := let σ := (l.st.st.spoil (E.S.writes h)); { l.st with st := { σ with n := σ.n + 2, zero := [] } } }
    setR 0 (some (.v n 0))
    setW 0 (some (.v (n + 1) 0))
    lowJump E { uses := #[], pos := 0, stop := 0, pinned := (l.st.top.vars ++ args.toList.flatMap Vl.vars) } node p j args

/-- Where the values of node `j` are read. The place in the journal is needed everywhere. -/
def usesOf (E : LEnv) (w : LW) (j : Nat) : Array (Array Nat) :=
  let t := E.G.nodes[j]!
  let u := t.uses 0 #[]
  if w.claims[j]!.moving then
    let i := E.states[j]!.n - 1
    let u := if u.size ≤ i then u ++ Array.replicate (i + 1 - u.size) #[] else u
    u.set! i (Array.range t.size)
  else u

/-- Write all nodes. -/
def lowAll : Nat → LM Unit
  | 0 => throw "too much"
  | f + 1 => do
    let w ← get
    match w.todo with
    | (node, l, lo, t, p, q) :: rest =>
      set { w with todo := rest, lo }
      item (.label l)
      lowTree E node (usesOf E w node) t p q
      lowAll f
    | [] =>
      -- a node that something jumps to
      match (List.range w.entries.size).find? fun j => (w.entries[j]!).isSome && !w.written[j]! with
      | none => return
      | some j =>
        let e := (w.entries[j]!).get!
        let ws := e.words.foldl (fun (a : Array (Option Vl)) x => a.set! x.1 (some x.2)) (Array.replicate E.pool.size none)
        let t := E.G.nodes[j]!
        set { w with written := w.written.set! j true, lo := { regs := e.regs, words := ws, st := e.st } }
        item (.label e.label)
        lowTree E j (usesOf E w j) t 0 t.size
        lowAll f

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

/-- The graph, with the place in the journal as the last argument where the code wants it. -/
def GTree.withTops (tops : Std.HashMap (Nat × Nat) Vl) (j : Nat) : GTree → Nat → GTree
  | .op o k, p => .op o (k.withTops tops j (p + 1))
  | .br w c a b y n, p => .br w c a b (y.withTops tops j (p + 1 + n.size)) (n.withTops tops j (p + 1))
  | .jump i args, p => .jump i (match tops[(j, p)]? with | some x => args.set! (args.size - 1) x | none => args)
  | .call h r u i args, p => .call h r u i (match tops[(j, p)]? with | some x => args.set! (args.size - 1) x | none => args)
  | t, _ => t

def GTree.hasCalls (p : UInt32 → Bool) : GTree → Bool
  | .op _ k => k.hasCalls p
  | .br _ _ _ _ y n => y.hasCalls p || n.hasCalls p
  | .call h .. => p h
  | _ => false

def GTree.stores : GTree → Nat
  | .op (.store ..) k => 1 + k.stores
  | .op _ k => k.stores
  | .br _ _ _ _ y n => max y.stores n.stores
  | _ => 0

/-- Resolve labels. -/
def assemble (items : Array Item) (missL : Nat) : Except String (ByteArray × Std.HashMap Nat Nat) := do
  let mut at_ : Std.HashMap Nat Nat := {}
  let mut pc := 0
  -- a jump to what follows is nothing
  let mut code : Array Item := #[]
  for k in List.range items.size do
    match items[k]!, items[k + 1]? with
    | .goto l, some (.label l') => if l != l' then code := code.push items[k]!
    | i, _ => code := code.push i
  for i in code do
    match i with
    | .label l => at_ := at_.insert l pc
    | .insn i | .jcc i _ => pc := pc + i.slots
    | .goto _ => pc := pc + 1
  let _ := missL
  let mut b := ByteArray.empty
  let mut here := 0
  for i in code do
    let off (l : Nat) : Except String Int16 := do
      let some t := at_[l]? | throw s!"label {l}"
      let d : Int := (t : Int) - here - 1
      if d < -32768 || d > 32767 then throw "a long jump"
      return Int16.ofInt d
    match i with
    | .label _ => pure ()
    | .insn i => b := pushCode b i; here := here + i.slots
    | .goto l => b := pushCode b (.ja (← off l)); here := here + 1
    | .jcc i l =>
      let o ← off l
      b := pushCode b (match i with
        | .jcc64Imm c d _ v => .jcc64Imm c d o v | .jcc64Reg c d s _ => .jcc64Reg c d s o
        | .jcc32Imm c d _ v => .jcc32Imm c d o v | .jcc32Reg c d s _ => .jcc32Reg c d s o | i => i)
      here := here + 1
  return (b, at_)

/-- A graph's code: the text, the notes for `codeOk`, and the graph as it is now. `roams`: how much of the stack the graph may touch at addresses
that it only has a bound for. -/
def lowerKind (L : Lims) (S : CallSpec) (C : KCert) (roams : Nat) : Except String (ByteArray × Notes × Graph) := do
  let G := C.graph
  let touched := G.nodes.toList.flatMap (·.touch S)
  let used := touched.foldl (fun m s => if s.2 ≤ 0x200000000 + L.stack && s.1 ≥ 0x200000000 then max m s.2 else m) 0x200001000
  let deep := max (if roams > 0 then 0x200000000 + roams + 4096 else 0) ((used + 4095) / 4096 * 4096)
  let hit (a : Nat) : Bool := touched.any fun s => decide (s.1 < a + 8 ∧ a < s.2)
  -- words of the first frame, from the top; then above what is used
  let inFrame := if roams > 0 then [] else ((List.range 512).reverse.map fun j => 0x200000000 + 8 * j).filter fun a => !hit a
  let pairs := 128
  let jnl := deep
  let above := (List.range 512).map fun j => jnl + 16 * pairs + 8 * j
  let pool := ((inFrame ++ above).filter fun a => (near a.toUInt64 r10).isSome).toArray.map (·.toUInt64)
  let pool := pool.extract 0 200
  if pool.size < 32 || jnl + 16 * pairs > 0x200000000 + L.stack then throw "no room on the stack"
  let Y : Lay := { units := pool[0]!, ret := pool[1]!, jnl := jnl.toUInt64, pairs }
  let mine := (pool.toList.map fun a => (a.toNat, a.toNat + 8)) ++ [(jnl, jnl + 16 * pairs)]
  let mine := (mine.toArray.qsort fun a b => a.1 < b.1).toList
  let mine := (mine.foldl (init := []) fun (l : List (Nat × Nat)) s => match l with | t :: r => if s.1 ≤ t.2 then (t.1, max t.2 s.2) :: r else s :: l | [] => [s])
  let tables := G.nodes.any (·.hasCalls fun h => ((S.reads h).getD []).any fun q => match q with | .slices .. => true | _ => false)
  let E : LEnv := { L, S, G, states := C.states, Y, pool, mine, tables }
  let start : Lo :=
    { regs := #[none, some (.k 0x400000000), some (.v 0 0), some (.v 1 0), none, none, none, none, none, none], words := Array.replicate pool.size none,
      st := { st := { pc := 0, regs := #[], frames := [], units := none, cells := [], stale := [], bnds := [], zero := [], n := 2 }, top := .k Y.jnl, logged := [] } }
  let mut claims : Array Claim := Array.replicate G.nodes.size {}
  for _ in List.range 60 do
    let w0 : LW := { entries := Array.replicate G.nodes.size none, written := Array.replicate G.nodes.size false, claims, lo := start }
    let first : LM Unit := do
      modify fun w => { w with written := w.written.set! 0 true }
      -- the units in their word: the first instruction
      emitI (.stx .b8 10 3 (← wordOffset E 0)); setW 0 (some (.v 1 0))
      let t := G.nodes[0]!
      lowTree E 0 (t.uses 0 #[]) t 0 t.size
      lowAll E 1000000
      item (.label missLabel); emitI (.alu64Imm .mov 0 0); emitI .exit
    let ((), w) ← first.run w0
    if w.again then claims := w.claims else
      let (text, at_) ← assemble w.items missLabel
      let states := (Array.range G.nodes.size).map fun j => match w.entries[j]! with
        | some e => { e.st with st := { e.st.st with pc := at_.getD e.label 0 } }
        | none => { start.st with st := { start.st.st with regs := (start.regs.push (some (.k r10))) } }
      return (text, { states, lay := Y, fuel := 100000 }, ⟨(Array.range G.nodes.size).map fun j => (G.nodes[j]!).withTops w.tops j 0⟩)
  throw "claims do not settle"

end Trjitt.Decompile.Kind
