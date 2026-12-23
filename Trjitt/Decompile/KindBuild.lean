-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindTrace

/-!
# Building a merged graph

From what some runs did (`Seen`) to a graph and the notes that `certifyKind` wants. Nothing here is trusted.

A node is an instruction that runs reached from more than one place, or the one behind a system call, at a depth of calls. `emit` follows the program
from what is known at a node, with the check's own `kstep`: for each instruction it offers the operation that the graph should have. What is known
at a node is what all ways to it agree on (`join`), so nodes are emitted again until nothing changes. A store to the stack or the heap is left out,
unless a load or a system call turns out to need it (`keep`): then all starts again.

At last, values that nobody reads go (`trim`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- A tree whose jumps still have the state they arrive with. -/
inductive BTree where
  | op (o : GOp) (k : BTree)
  /-- What is known depends on these values, though no operation reads them. -/
  | use (xs : List Vl) (k : BTree)
  | br (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : BTree)
  | edge (σ : KSt)
  | done (r0 units : Vl)
  | call (h : UInt32) (regs : Array Vl) (units : Vl) (σ : KSt)
  | miss (why : String)
  deriving Inhabited

structure BEnv where
  P : VerifiedProgram
  L : Lims
  S : CallSpec
  seen : Seen
  keep : List (Nat × Nat)
  /-- A function has a copy of its own for every chain of calls that leads to it. -/
  apart : Bool

/-- What came up on the way: ranges of the program's own memory that have to be stored, and instructions followed. -/
structure BLog where
  need : List (Nat × Nat) := []
  steps : Nat := 0
  why : Array String := #[]
  /-- An address was only bound to be on the stack. -/
  roams : Bool := false

abbrev BM := StateM BLog

section
variable (E : BEnv)

def overlaps (z : List (Nat × Nat)) (l h : Nat) : Bool := z.any fun s => decide (s.1 < h ∧ l < s.2)

def ownRange (l : Nat) : Bool := l / 2 ^ 32 == 2 || l / 2 ^ 32 == 3

def giveUp (s : String) : BM BTree := do modify fun g => { g with why := g.why.push s }; return .miss s
def want (l h : Nat) : BM Unit := modify fun g => { g with need := (l, h) :: g.need }

/-- The ranges of stale bytes that an access in `[l, h)` might read have to be stored. The state as if they had been: all starts again anyway. -/
def wantIn (σ : KSt) (l h : Nat) : BM KSt := do
  for s in σ.stale do if s.1 < h && l < s.2 then want (max s.1 l) (min s.2 h)
  return { σ with stale := cutRange l h σ.stale }

/-- The part of the stack that an address may be in. -/
def stackRoom (E : BEnv) : Nat := min (E.L.stack - 32768) (((E.seen.deep - 0x200000000).toNat + 4095) / 4096 * 4096)

/-- Where addresses pointed before, as a start and a length less one. -/
def areas (E : BEnv) (a : UInt8) : List (UInt64 × UInt64) :=
  (if a &&& 8 != 0 then [(0x400000000, 0x7fffffff)] else []) ++ (if a &&& 1 != 0 then [(0x200000000, (stackRoom E).toUInt64 - 1)] else []) ++
  (if a &&& 2 != 0 then [(0x300000000, E.L.heap.toUInt64 - 1)] else []) ++ (if a &&& 4 != 0 then [(0x100000000, 0x7fffffff)] else []) ++
  (if a &&& 16 != 0 then [(0, 0x7fffffff)] else [])

/-- A bound for a length: the next power of two. -/
def lengthBound (n : UInt64) : UInt64 := if n ≤ 64 then 64 else if n ≤ 1024 then 1024 else if n ≤ 16384 then 16384 else 0x7fffffff

/-- Where an address may be, if that is known well enough to tell regions apart. -/
def KSt.close (σ : KSt) (a : Vl) : Option (Nat × Nat) := (σ.span a).bind fun s => if s.2 - s.1 < 2 ^ 32 then some s else none

def wrap (os : List GOp) (t : BTree) : BTree := os.foldr .op t

/-- What the graph does for a part of a known word (`stepPart`). -/
def partOps (σ : KSt) (x : Vl) (w : MemWidth) (n i : Nat) : List GOp :=
  match x with
  | .k _ => []
  | .v .. =>
    let s := if i = 0 then [] else [GOp.alu false true .rsh x (.k (8 * i).toUInt64)]
    let y := if i = 0 then x else .v σ.n 0
    s ++ if i + w.bytes.toNat = n then [] else [maskOp y w]

def unitsAt (σ : KSt) : Vl := (σ.units.getD (.k 0)).plus (0 - 1)

/-- Follow the program from `σ`. `first`: this is the node itself. -/
def emit : Nat → Bool → KSt → BM BTree
  | 0, _, _ => giveUp "too long"
  | f + 1, first, σ => do
    let pc := σ.pc
    if !first && E.seen.has pc 8 then return .edge σ
    modify fun g => { g with steps := g.steps + 1 }
    let some i := E.P.insns[pc]! | giveUp s!"{pc}: no instruction"
    let nx := pc + i.slots
    -- go on with these operations
    let go (os : List GOp) : BM BTree := match kstep E.P E.L σ (os.foldr .op .miss) with
      | some (.one τ .miss) => do return wrap os (← emit f false τ)
      | _ => giveUp s!"{pc}: refused {(repr i).pretty 200}"

    -- the region an address is in; the way that runs took most is asked for first
    let within (a : Vl) (rs : List (UInt64 × UInt64)) : BM BTree := do
      if rs.any (·.1 == 0x200000000) then modify fun g => { g with roams := true }
      rs.foldr (fun (lo, n) (rest : KSt → BM BTree) s => do
        let a' := a.plus (0 - lo)
        return .br false .gt a' (.k n) (← rest s) (← emit f true (s.side false .gt a' (.k n) false))) (fun _ => return .miss "another region") σ
    let guard (a : Vl) : BM BTree := within a (areas E (E.seen.area.get! pc))
    -- a range that starts in the heap and reaches past its end
    let edge (l h : Nat) (w : MemWidth) : Bool := l < h && 0x300000000 ≤ l && l + w.bytes.toNat ≤ 0x300000000 + E.L.heap && h + w.bytes.toNat > 0x300000000 + E.L.heap
    let tighten (a : Vl) (l : Nat) (w : MemWidth) : BM BTree := do
      let a' := a.plus (0 - l.toUInt64)
      let n := (0x300000000 + E.L.heap - w.bytes.toNat - l).toUInt64
      return .br false .gt a' (.k n) (.miss "past the heap") (← emit f true (σ.side false .gt a' (.k n) false))
    let alu (w32 imm : Bool) (op : AluOp) (d : Reg) (b : Option Vl) : BM BTree :=
      match (if op = .mov then some (Vl.k 0) else σ.reg d), b with
      | some a, some b =>
        if (fold E.P.version w32 imm op a b).isSome then go [] else
        -- a pointer and an index: with a bound for the index the sum has one
        let index := match a, b with
          | .v .., .v .. => if w32 || op != .add then none else match σ.close a, σ.close b with
            | some s, none => if s.1 ≥ 2 ^ 32 then some b else none
            | none, some s => if s.1 ≥ 2 ^ 32 then some a else none
            | _, _ => none
          | _, _ => none
        match index with
        | some x =>
          let n := (E.seen.given.getD (pc, 0) (0, 0xffffffffffffffff)).2
          if n < 0x100000 then do return .br false .gt x (.k 0xffffff) (.miss "a large index") (← emit f true (σ.side false .gt x (.k 0xffffff) false))
          else go [.alu w32 imm op a b]
        | none => go [.alu w32 imm op a b]
      | _, _ => go []
    let store (w : MemWidth) (a x : Option Vl) : BM BTree := match a with
      | none => giveUp s!"{pc}: store to nowhere known"
      | some a => match σ.close a with
        | none => guard a
        | some (l, h) => if edge l h w then tighten a l w else
          let h' := h + w.bytes.toNat
          if E.L.own l (h' - l) && !overlaps E.keep l h' && h - l < 65536 then go []
          else match x with
            | some x => go [.store w a x]
            | none => giveUp s!"{pc}: store of an unknown value"
    let branch (w32 : Bool) (c : JmpCond) (a b : Option Vl) : BM BTree := match a, b with
      | some (.k _), some (.k _) => go []
      | some a, some b => match kstep E.P E.L σ (.br w32 c a b .miss .miss) with
        | some (.two σ₁ _ σ₂ _) => do
          let y ← if E.seen.has pc 2 then emit f false σ₁ else pure (.miss "not seen")
          let n ← if E.seen.has pc 4 then emit f false σ₂ else pure (.miss "not seen")
          return .br w32 c a b y n
        | _ => giveUp s!"{pc}: branch"
      | _, _ => giveUp s!"{pc}: branch on an unknown value"
    -- one of the values that were seen
    let oneOf (x : Vl) (l : List UInt64) : BM BTree := l.foldr (fun c (rest : KSt → BM BTree) s => do
        return .br false .eq x (.k c) (← emit f true (s.side false .eq x (.k c) true)) (← rest (s.side false .eq x (.k c) false))) (fun _ => return .miss "not seen") σ
    match i with
    | .alu64Imm op d imm => alu false true op d (some (.k (sext32To64 imm)))
    | .alu64Reg op d s => alu false false op d (σ.reg s)
    | .alu32Imm op d imm => alu true true op d (some (.k (sext32To64 imm)))
    | .alu32Reg op d s => alu true false op d (σ.reg s)
    | .endian e d => match σ.reg d with
      | some (.v i c) => go [.endian e (.v i c)]
      | _ => go []
    | .lddw .. | .ja .. | .callImm .. => go []
    | .ldx w _ s off => match (σ.reg s).map (·.plus (offV off)) with
      | none => giveUp s!"{pc}: load from nowhere known"
      | some a =>
        -- a word of the stack at a known place may be forgotten, others not
        let known (x : Vl) (t : BTree) : BTree := match a with | .k _ => t | _ => .use [a, x] t
        if let some x := σ.find a w then return known x (← go []) else
        if σ.blank E.L a w then go [] else
        match σ.around a w with
        | some (x, n, i) => return known x (← go (partOps σ x w n i))
        | none => match σ.close a with
          | none => guard a
          | some (l, h) =>
            if edge l h w then tighten a l w else
            if σ.fresh a w.bytes.toNat then go [.load w a] else do emit f true (← wantIn σ l (h + w.bytes.toNat))
    | .stx w d s off => store w ((σ.reg d).map (·.plus (offV off))) (σ.reg s)
    | .stImm w d off imm => store w ((σ.reg d).map (·.plus (offV off))) (some (.k (sext32To64 imm)))
    | .jcc64Imm c d _ imm => branch false c (σ.reg d) (some (.k (sext32To64 imm)))
    | .jcc64Reg c d s _ => branch false c (σ.reg d) (σ.reg s)
    | .jcc32Imm c d _ imm => branch true c (σ.reg d) (some (.k (sext32To64 imm)))
    | .jcc32Reg c d s _ => branch true c (σ.reg d) (σ.reg s)
    | .callReg r => match σ.reg r with
      | some (.k _) => go []
      | some x => oneOf x (E.seen.goes.getD pc #[]).toList
      | none => giveUp s!"{pc}: callx to nowhere known"
    | .exit => match σ.frames with
      | [] => match σ.reg 0 with
        | some r => return .done r (unitsAt σ)
        | none => giveUp s!"{pc}: result not known"
      | fr :: _ => match fr.ret with
        | .k _ => go []
        | x => oneOf x (E.seen.goes.getD pc #[]).toList
    | .callSyscall h =>
      if !E.seen.has nx 1 then return .miss "a call that does not return" else
      if (List.range (E.S.args h)).any fun i => (σ.regs.getD (i + 1) none).isNone then giveUp s!"{pc}: an argument is not known" else
      match E.S.reads h with
      | none => giveUp s!"{pc}: system call {h}"
      | some ps =>
        -- an argument of which too little is known: a pointer (`false`) or a length
        let open_ (i : Nat) (len : Bool) (x : Option Vl) : List (Nat × Bool × Vl) := match x with
          | some x => if (σ.close x).isNone then [(i, len, x)] else []
          | none => []
        -- the entries of a table that nobody knows are loaded
        let blind := ps.flatMap fun q => match q with
          | .slices r l => match σ.reg r, σ.reg l with
            | some a, some (.k n) => (List.range (2 * min 64 n.toNat)).filterMap fun i =>
                let b := a.plus (8 * i).toUInt64
                if (σ.find b .b8).isNone && (σ.span b).isSome then some b else none
            | _, _ => []
          | _ => []
        let entries := ps.flatMap fun q => match q with
          | .slices r l => match σ.reg r, σ.reg l with
            | some a, some (.k n) => (List.range (2 * min 64 n.toNat)).filterMap fun i => σ.find (a.plus (8 * i).toUInt64) .b8
            | _, _ => []
          | _ => []
        match blind with
        | b :: _ =>
          let σ ← if σ.fresh b 8 then pure σ else match σ.span b with | some (lo, hi) => wantIn σ lo (hi + 8) | none => pure σ
          return .op (.load .b8 b) (← emit f true (σ.peek .b8 b))
        | [] =>
        let vague := ((ps ++ (E.S.writes h).getD []).flatMap Part.all).flatMap fun q => match q with
          | .fixed r _ => open_ r.toNat false (σ.reg r)
          | .upTo r l | .table r l => open_ r.toNat false (σ.reg r) ++ open_ l.toNat true (σ.reg l)
          | .slices r l => match σ.reg r, σ.reg l with
            | some a, some (.k n) => (List.range (min 64 n.toNat)).flatMap fun i =>
                open_ (8 + i) false (σ.find (a.plus (16 * i).toUInt64) .b8) ++ open_ (8 + i) true (σ.find (a.plus (16 * i + 8).toUInt64) .b8)
            | _, _ => []
        match vague with
        | (i, len, x) :: _ =>
          let (r, n) := E.seen.given.getD (pc, i) (0, 0)
          if len then
            let n := lengthBound n
            return .br false .gt x (.k n) (.miss "longer") (← emit f true (σ.side false .gt x (.k n) false))
          else within x (areas E r)
        | [] =>
        let mut σ' := σ
        let mut known := true
        for q in ps.flatMap Part.all do
          match σ.part q with
          | none => known := false
          | some l => for r in l do
              if let some (lo, hi) := σ.span r.1 then if !σ.fresh r.1 r.2 then σ' ← wantIn σ' lo (hi + r.2)
        if !known then giveUp s!"{pc}: what call {h} reads is not known"
        else if σ'.stale != σ.stale then emit f true σ'
        else return .use entries <| .call h ((List.range 5).map fun i => (σ.regs.getD (i + 1) none).getD (.k 0)).toArray (unitsAt σ) (σ.after E.S h)

end

/-! ## What is known at a node -/

/-- Where a value is. -/
inductive Loc where
  | reg (r : Nat)
  | saved (k r : Nat)
  | units
  | cell (a : UInt64) (w : MemWidth)
  /-- A cell at a parameter and a constant. -/
  | at_ (p : Nat) (c : UInt64) (w : MemWidth)
  deriving BEq, Inhabited, Repr

def KFrame.get (f : KFrame) : Nat → Option Vl
  | 0 => some f.ret | 1 => f.r6 | 2 => f.r7 | 3 => f.r8 | _ => f.r9

/-- A node: what is known, and where its parameters are in a state that arrives. -/
structure Tmpl where
  σ : KSt
  params : Array Loc
  /-- How often its bounds have grown. -/
  grown : Nat := 0
  deriving Inhabited

/-- The value at a place, in a state; `args`: the parameters there. -/
def KSt.at_ (L : Lims) (σ : KSt) (args : Array Vl) : Loc → Option Vl
  | .reg r => σ.regs.getD r none
  | .saved k r => (σ.frames[k]?).bind (·.get r)
  | .units => σ.units
  | .cell a w => match σ.find (.k a) w with
    | some x => some x
    | none => if σ.blank L (.k a) w then some (.k 0) else none
  | .at_ p c w => (args[p]?).bind fun a => σ.find (a.plus c) w

def argsOf (L : Lims) (t : Tmpl) (σ : KSt) : Array Vl := t.params.foldl (fun as l => as.push ((σ.at_ L as l).getD (.k 0))) #[]

/-- Which parameter a pair of values gets. -/
structure Pairs where
  ids : Std.HashMap (Option Nat × Option Nat × UInt64) (Nat × UInt64) := {}
  params : Array Loc := #[]

def Vl.base : Vl → Option Nat × UInt64
  | .k c => (none, c)
  | .v i c => (some i, c)

/-- The value of both, in the parameters: the same constant, a parameter that is there already moved by a constant, or a new one. -/
def Pairs.of (g : Pairs) (l : Loc) (x y : Vl) : Vl × Pairs :=
  let (i, c) := x.base
  let (j, d) := y.base
  if i.isNone && j.isNone && c = d then (.k c, g) else
  match g.ids[(i, j, c - d)]? with
  | some (p, c0) => (.v p (c - c0), g)
  | none => (.v g.params.size 0, { ids := g.ids.insert (i, j, c - d) (g.params.size, c), params := g.params.push l })

/-- The pair is there already (for addresses). -/
def Pairs.look (g : Pairs) (x y : Vl) : Option Vl :=
  let (i, c) := x.base
  let (j, d) := y.base
  if i.isNone && j.isNone then (if c = d then some (.k c) else none) else (g.ids[(i, j, c - d)]?).map fun (p, c0) => .v p (c - c0)

def meetRanges (a b : List (Nat × Nat)) : List (Nat × Nat) := a.flatMap fun s => b.filterMap fun t => if max s.1 t.1 < min s.2 t.2 then some (max s.1 t.1, min s.2 t.2) else none

/-- Ranges in order, those that touch as one. -/
def tidy (z : List (Nat × Nat)) : List (Nat × Nat) :=
  ((z.toArray.qsort fun a b => a.1 < b.1).foldl (init := []) fun (l : List (Nat × Nat)) s => match l with
    | t :: r => if s.1 ≤ t.2 then (t.1, max t.2 s.2) :: r else s :: l
    | [] => [s]).reverse

/-- Bounds of a whole region, or none. -/
def widen (l h : Nat) : Option (Nat × Nat) := if l / 2 ^ 32 = h / 2 ^ 32 then some (l / 2 ^ 32 * 2 ^ 32, l / 2 ^ 32 * 2 ^ 32 + 0xffffffff) else none

/-- What both the node (`t`) and a state that arrives (`σ`) know. The first time `t` is that state. -/
def join (L : Lims) (t : Tmpl) (σ : KSt) : Tmpl := Id.run do
  let τ := t.σ
  let args := argsOf L t σ
  let mut g : Pairs := {}
  let both (g : Pairs) (l : Loc) (x : Option Vl) : Option Vl × Pairs := match x, σ.at_ L args l with
    | some x, some y => let (v, g) := g.of l x y; (some v, g)
    | _, _ => (none, g)
  let mut regs := #[]
  for r in List.range 11 do
    let (v, g') := both g (.reg r) (τ.regs.getD r none)
    g := g'; regs := regs.push v
  let mut frames := #[]
  let mut k := 0
  for f in τ.frames do
    let (ret, g1) := both g (.saved k 0) (some f.ret)
    let (r6, g2) := both g1 (.saved k 1) f.r6
    let (r7, g3) := both g2 (.saved k 2) f.r7
    let (r8, g4) := both g3 (.saved k 3) f.r8
    let (r9, g5) := both g4 (.saved k 4) f.r9
    g := g5; k := k + 1
    frames := frames.push { ret := ret.getD (.k 0), r6, r7, r8, r9, r10 := f.r10 : KFrame }
  let (units, g') := both g .units τ.units
  g := g'
  let mut cells := #[]
  -- constant addresses first, so that the parameters they hold are there for the others
  for c in τ.cells do
    if let .k a := c.a then
      let (v, g') := both g (.cell a c.w) (some c.x)
      if let some v := v then g := g'; cells := cells.push { a := .k a, w := c.w, x := v : Cell }
  for c in τ.cells do
    if let .v p d := c.a then
      if let some y := args[p]? then
        if let some a := g.look c.a (y.plus d) then
          if let some y := σ.find (y.plus d) c.w then
            if let .v q e := a then
              let (v, g') := g.of (.at_ q e c.w) c.x y
              g := g'; cells := cells.push { a, w := c.w, x := v }
  -- bounds
  let mut bnds := []
  let args' := g.params.foldl (fun (as : Array (Option Vl × Vl)) l => as.push (τ.at_ L (as.map (·.1.getD (.k 0))) l, (σ.at_ L (as.map (·.2)) l).getD (.k 0))) #[]
  let mut grew := false
  for p in List.range g.params.size do
    let (x, y) := args'[p]!
    if let (some (l, h), some (l', h')) := (x.bind τ.span, σ.span y) then
      let (a, b) := (min l l', max h h')
      let r := if a = l && b = h then some (a, b) else if t.grown < 3 then some (a, b) else widen a b
      if !(a = l && b = h) then grew := true
      if let some (a, b) := r then if a > 0 || b < 2 ^ 64 - 1 then bnds := ⟨.v p 0, a.toUInt64, b.toUInt64⟩ :: bnds
  return { σ := { pc := τ.pc, regs, frames := frames.toList, units, cells := cells.toList, stale := tidy (τ.stale ++ σ.stale), bnds, zero := tidy (meetRanges τ.zero σ.zero), n := g.params.size },
           params := g.params, grown := if grew then t.grown + 1 else t.grown }

/-- The node as the first state that arrives has it. -/
def Tmpl.first (L : Lims) (σ : KSt) : Tmpl :=
  let t : Tmpl := { σ, params := #[] }
  Id.run do
    let mut g : Pairs := {}
    let put (g : Pairs) (l : Loc) (x : Option Vl) : Option Vl × Pairs := match x with
      | some x => let (v, g) := g.of l x x; (some v, g)
      | none => (none, g)
    let mut regs := #[]
    for r in List.range 11 do
      let (v, g') := put g (.reg r) (σ.regs.getD r none)
      g := g'; regs := regs.push v
    let mut frames := #[]
    let mut k := 0
    for f in σ.frames do
      let (ret, g1) := put g (.saved k 0) (some f.ret)
      let (r6, g2) := put g1 (.saved k 1) f.r6
      let (r7, g3) := put g2 (.saved k 2) f.r7
      let (r8, g4) := put g3 (.saved k 3) f.r8
      let (r9, g5) := put g4 (.saved k 4) f.r9
      g := g5; k := k + 1
      frames := frames.push { ret := ret.getD (.k 0), r6, r7, r8, r9, r10 := f.r10 : KFrame }
    let (units, g') := put g .units σ.units
    g := g'
    let mut cells := #[]
    for c in σ.cells do
      if let .k a := c.a then
        let (v, g') := g.of (.cell a c.w) c.x c.x
        g := g'; cells := cells.push { a := .k a, w := c.w, x := v : Cell }
    for c in σ.cells do
      if let .v .. := c.a then
        if let some (.v q e) := g.look c.a c.a then
          let (v, g') := g.of (.at_ q e c.w) c.x c.x
          g := g'; cells := cells.push { a := .v q e, w := c.w, x := v }
    let mut bnds := []
    let vals := g.params.foldl (fun (as : Array Vl) l => as.push ((σ.at_ L as l).getD (.k 0))) #[]
    for p in List.range g.params.size do
      if let some (a, b) := σ.span vals[p]! then if a > 0 || b < 2 ^ 64 - 1 then bnds := ⟨.v p 0, a.toUInt64, b.toUInt64⟩ :: bnds
    return { t with σ := { pc := σ.pc, regs, frames := frames.toList, units, cells := cells.toList, stale := tidy σ.stale, bnds, zero := tidy σ.zero, n := g.params.size }, params := g.params }

def sameTmpl (a b : Tmpl) : Bool :=
  a.params == b.params && a.σ.regs == b.σ.regs && a.σ.frames == b.σ.frames && a.σ.units == b.σ.units && a.σ.cells == b.σ.cells && a.σ.stale == b.σ.stale && a.σ.zero == b.σ.zero && a.σ.bnds == b.σ.bnds

/-- The instruction, and who is waiting: how many callers, or which. -/
abbrev NKey := Nat × List UInt64

def keyOf (E : BEnv) (σ : KSt) : NKey :=
  (σ.pc, if E.apart then σ.frames.map fun f => match f.ret with | .k c => c | .v .. => 0 else [σ.frames.length.toUInt64])

def BTree.edges : BTree → List KSt
  | .op _ k | .use _ k => k.edges
  | .br _ _ _ _ y n => y.edges ++ n.edges
  | .edge σ | .call _ _ _ σ => [σ]
  | _ => []

structure Work where
  ids : Std.HashMap NKey Nat := {}
  tmpls : Array Tmpl := #[]
  trees : Array BTree := #[]
  need : List (Nat × Nat) := []
  why : Array String := #[]
  steps : Nat := 0
  roams : Bool := false

/-- Emit nodes until what is known at them does not change. -/
def settle (E : BEnv) : Nat → List Nat → Work → Work
  | 0, _, w => { w with why := w.why.push "no end" }
  | _, [], w => w
  | f + 1, j :: todo, w => Id.run do
    let (tree, g) := (emit E 100000 true w.tmpls[j]!.σ).run {}
    let mut w := { w with trees := w.trees.set! j tree, need := g.need ++ w.need, why := w.why ++ g.why, steps := w.steps + g.steps, roams := w.roams || g.roams }
    let mut todo := todo
    for σ in tree.edges do
      match w.ids[keyOf E σ]? with
      | none =>
        let i := w.tmpls.size
        w := { w with ids := w.ids.insert (keyOf E σ) i, tmpls := w.tmpls.push (Tmpl.first E.L σ), trees := w.trees.push (.miss "") }
        todo := i :: todo
      | some i =>
        let t := w.tmpls[i]!
        let t' := join E.L t σ
        if !sameTmpl t t' then
          w := { w with tmpls := w.tmpls.set! i t' }
          if !todo.contains i then todo := todo ++ [i]
    return settle E f todo w

/-! ## Only what is read -/

def mayFail : GOp → Bool
  | .alu (op := f) .. => !calm f
  | .load .. => true
  | _ => false

/-- Which variables of a tree are read, from its end. `live j p`: parameter `p` of node `j` is. Gives the set, as an array by variable. -/
def BTree.reads (live : Nat → Nat → Bool) (tgt : KSt → Nat × Array Vl) : BTree → Nat → Array Bool → Array Bool
  | .op o k, n, s =>
    let val := match o with | .store .. => 0 | _ => 1
    let s := k.reads live tgt (n + val) (if val = 1 then (if s.size ≤ n then s ++ Array.replicate (n + 1 - s.size) false else s) else s)
    let used := val = 0 || s.getD n false || mayFail o
    if !used then s else match o with
      | .alu _ _ _ a b => mark (mark s a) b
      | .endian _ a | .load _ a => mark s a
      | .store _ a x => mark (mark s a) x
  | .use xs k, n, s => xs.foldl mark (k.reads live tgt n s)
  | .br _ _ a b y m, n, s => mark (mark (m.reads live tgt n (y.reads live tgt n s)) a) b
  | .edge σ, _, s => into s σ
  | .done r u, _, s => mark (mark s r) u
  | .call _ regs u σ, _, s => regs.foldl mark (mark (into s σ) u)
  | .miss _, _, s => s
where
  mark (s : Array Bool) : Vl → Array Bool
    | .k _ => s
    | .v i _ => if i < s.size then s.set! i true else (s ++ Array.replicate (i - s.size) false).push true
  into (s : Array Bool) (σ : KSt) : Array Bool :=
    let (j, args) := tgt σ
    (List.range args.size).foldl (fun s p => if live j p then mark s args[p]! else s) s

/-- The tree without operations that nobody reads, in the parameters and variables that are left. `new`: the new number of a variable. -/
def BTree.final (used : Array Bool) (jump : (Vl → Vl) → KSt → Nat × Array Vl) : BTree → Nat → Nat → Array Nat → GTree
  | .op o k, n, n', new =>
    let m := ren new
    match o with
    | .store w a x => .op (.store w (m a) (m x)) (k.final used jump n n' new)
    | o =>
      let fails := mayFail o
      if used.getD n false || fails then
        let o := match o with | .alu w i f a b => .alu w i f (m a) (m b) | .endian e a => .endian e (m a) | .load w a => .load w (m a) | o => o
        .op o (k.final used jump (n + 1) (n' + 1) (new.push n'))
      else k.final used jump (n + 1) n' (new.push 0)
  | .use _ k, n, n', new => k.final used jump n n' new
  | .br w c a b y m, n, n', new => .br w c (ren new a) (ren new b) (y.final used jump n n' new) (m.final used jump n n' new)
  | .edge σ, _, _, new => let (j, args) := jump (ren new) σ; .jump j args
  | .done r u, _, _, new => .done (ren new r) (ren new u)
  | .call h regs u σ, n, n', new =>
    -- the answer and the units
    let new' := (new.push n').push (n' + 1)
    let _ := n
    let (j, args) := jump (ren new') σ
    .call h (regs.map (ren new)) (ren new u) j args
  | .miss _, _, _, _ => .miss
where
  ren (new : Array Nat) : Vl → Vl
    | .k c => .k c
    | .v i c => .v (new.getD i 0) c

/-- A node's state without what is known in terms of parameters that are gone. `one more`: a parameter at the end that the code's writer may use. -/
def Tmpl.cut (t : Tmpl) (live : Array Bool) : KSt := Id.run do
  let mut new := #[]
  let mut n := 0
  for p in List.range t.params.size do
    new := new.push n
    if live.getD p false then n := n + 1
  let ok (x : Vl) : Bool := match x with | .k _ => true | .v i _ => live.getD i false
  let m (x : Vl) : Vl := match x with | .k c => .k c | .v i c => .v (new.getD i 0) c
  let o (x : Option Vl) : Option Vl := x.bind fun x => if ok x then some (m x) else none
  let σ := t.σ
  return { σ with regs := σ.regs.map o, frames := σ.frames.map fun f => { f with ret := (o (some f.ret)).getD (.k 0), r6 := o f.r6, r7 := o f.r7, r8 := o f.r8, r9 := o f.r9 },
                  units := o σ.units, cells := (σ.cells.filter fun c => ok c.a && ok c.x).map fun c => ⟨m c.a, c.w, m c.x⟩,
                  bnds := (σ.bnds.filter fun b => ok b.a).map fun b => ⟨m b.a, b.lo, b.hi⟩, n := n + 1 }

structure Built where
  cert : KCert
  nodes : Nat
  ops : Nat
  /-- Why parts of the program are missing. -/
  why : Array String
  rounds : Nat
  /-- Up to here addresses that are only bound may go on the stack. -/
  roams : Nat := 0

def GTree.ops : GTree → Nat
  | .op _ k => 1 + k.ops
  | .br _ _ _ _ y n => 1 + y.ops + n.ops
  | _ => 0

def finish (E : BEnv) (w : Work) (rounds : Nat) : Built := Id.run do
  let tgt (σ : KSt) : Nat × Array Vl := let j := w.ids.getD (keyOf E σ) 0; (j, argsOf E.L w.tmpls[j]! σ)
  -- which parameters are read; where a caller goes on, and the units, always are
  let must (t : Tmpl) : Array Bool := t.params.map fun l => match l with | .units => true | .saved _ 0 => true | _ => false
  let grow (t : Tmpl) (s : Array Bool) : Array Bool := Id.run do
    let mut s := s
    for f in t.σ.frames do if let .v i _ := f.ret then s := s.set! i true
    if let some (.v i _) := t.σ.units then s := s.set! i true
    return s
  let mut live := w.tmpls.map fun t => grow t (must t)
  let mut reads := w.tmpls.map fun _ => (#[] : Array Bool)
  let mut go := true
  let mut left := 4 * w.tmpls.size + 8
  while go && left > 0 do
    go := false
    left := left - 1
    for j in (List.range w.tmpls.size).reverse do
      let t := w.tmpls[j]!
      let now := live
      let r := w.trees[j]!.reads (fun i p => now[i]!.getD p false) tgt t.params.size (Array.replicate t.params.size false)
      reads := reads.set! j r
      let l := (List.range t.params.size).map (fun p => live[j]!.getD p false || r.getD p false) |>.toArray
      if l != live[j]! then live := live.set! j l; go := true
  let lv := live
  let jump (m : Vl → Vl) (σ : KSt) : Nat × Array Vl :=
    let (j, args) := tgt σ
    (j + 1, (((List.range args.size).filter fun p => lv[j]!.getD p false).map fun p => m args[p]!).toArray.push (.k 0))
  let mut nodes := #[GTree.miss]
  let mut states := #[startSt E.P E.L]
  for j in List.range w.tmpls.size do
    let t := w.tmpls[j]!
    let mut new := #[]
    let mut n := 0
    for p in List.range t.params.size do
      new := new.push n
      if lv[j]!.getD p false then n := n + 1
    nodes := nodes.push (w.trees[j]!.final reads[j]! jump t.params.size (n + 1) new)
    states := states.push (t.cut lv[j]!)
  -- the start: `r2` and the units
  let (j, args) := jump id (startSt E.P E.L)
  nodes := nodes.set! 0 (.jump j args)
  return { cert := { graph := ⟨nodes⟩, states, fuel := w.steps + 1000 }, nodes := nodes.size, ops := nodes.foldl (fun n t => n + t.ops) 0, why := w.why, rounds, roams := if w.roams then stackRoom E else 0 }

/-- **The graph of what was seen**, with its notes. -/
def build (P : VerifiedProgram) (L : Lims) (S : CallSpec) (seen : Seen) (apart : Bool) : Nat → List (Nat × Nat) → Nat → Built
  | 0, _, r => { cert := { graph := ⟨#[.miss]⟩, states := #[startSt P L], fuel := 1 }, nodes := 1, ops := 0, why := #["no end of keeping"], rounds := r }
  | f + 1, keep, r =>
    let E : BEnv := { P, L, S, seen, keep, apart }
    let s0 := startSt P L
    let w := settle E 20000 [0] { ids := ({} : Std.HashMap NKey Nat).insert (keyOf E s0) 0, tmpls := #[Tmpl.first L s0], trees := #[.miss ""] }
    if w.need.isEmpty then finish E w r else build P L S seen apart f (tidy (w.need ++ keep)) (r + 1)

end Trjitt.Decompile.Kind
