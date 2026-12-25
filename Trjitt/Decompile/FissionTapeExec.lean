import Trjitt.Decompile.FissionTx

/-!
# Running a program on a tape's own values

The checker's symbolic machine. A value is a constant or a node of a table (`Tab`) in which equal
expressions are one node. The tape's operations go into the table first, through the same
simplifying constructors (`mkBin`, `mkUn`) that the recorder folds with; the program's instructions
then go through them too, so what the program computes and what the tape computes meet in one node
whenever they are the same expression up to those rules. What the tape's guards establish are facts
about nodes (`Facts`), and a branch on a value that is not a constant is taken only where a fact
decides it.

Bytes of memory are `Cell`s: a constant, a byte of the accounts as they were, or a byte of a node.
An account may be reached through a window (`Win`): at an address that is a recorded one plus the
value of a RANGE.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape)

/-! ## The table -/

inductive Atom where
  | k (v : UInt64)
  | v (n : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

def Atom.isConst : Atom → Bool
  | .k _ => true
  | .v _ => false

inductive Node where
  /-- The value of tape operation `i`, as the tape computes it. -/
  | raw (i : Nat)
  | load (w : MemWidth) (a : Nat)
  | loadx (w : MemWidth) (a : Nat) (d : Atom)
  | un (op : UnOp) (a : Atom)
  | bin (op : BinOp) (a b : Atom)
  /-- `w` bytes of program `p`'s read-only data at guest address `a`. -/
  | ro (p : Nat) (w : MemWidth) (a : Atom)
  deriving DecidableEq, Repr, Inhabited

deriving instance Hashable for MemWidth
deriving instance Hashable for Node

structure Tab where
  nodes : Array Node := #[]
  idx : Std.HashMap Node Nat := {}

/-- `t'` has `t`'s nodes where they were. -/
def Tab.Le (t t' : Tab) : Prop := ∀ (i : Nat) (n : Node), t.nodes[i]? = some n → t'.nodes[i]? = some n

theorem Tab.Le.rfl {t : Tab} : t.Le t := fun _ _ h => h
theorem Tab.Le.trans {a b c : Tab} (h : a.Le b) (g : b.Le c) : a.Le c := fun i n e => g i n (h i n e)

/-- Computations that may add to the table, and never change what is in it. -/
structure TM (α : Type) where
  run : Tab → Except String (α × Tab)
  mono : ∀ {t : Tab} {a : α} {t' : Tab}, run t = .ok (a, t') → t.Le t'

instance : Monad TM where
  pure a := ⟨fun t => .ok (a, t), fun h => by cases h; exact .rfl⟩
  bind x f := ⟨fun t => match x.run t with
      | .ok (a, t') => (f a).run t'
      | .error e => .error e, fun {t _ _} h => by
    cases hx : x.run t with
    | error e => simp [hx] at h
    | ok r => simp only [hx] at h; exact (x.mono hx).trans ((f r.1).mono h)⟩

/-- No value, and why. -/
def fail {α : Type} (e : String) : TM α := ⟨fun _ => .error e, fun h => by cases h⟩

def ensure (p : Prop) [Decidable p] (e : String) : TM Unit := if p then pure () else fail e

/-- The table as it is. -/
def table : TM Tab := ⟨fun t => .ok (t, t), fun h => by cases h; exact .rfl⟩

def ofExcept {α : Type} (x : Except String α) : TM α :=
  match x with
  | .ok a => pure a
  | .error e => fail e

def pick {α : Type} (c : Bool) (x y : TM α) : TM α := if c then x else y

def Tab.get (t : Tab) (x : Atom) : Option Node :=
  match x with
  | .k _ => none
  | .v n => t.nodes[n]?

def push (n : Node) : TM Atom where
  run t := .ok (.v t.nodes.size, { nodes := t.nodes.push n, idx := t.idx.insert n t.nodes.size })
  mono := fun {t _ _} h => by
    cases h
    intro i m hi
    have hlt : i < t.nodes.size := (Array.getElem?_eq_some_iff.mp hi).1
    rw [Array.getElem?_push_lt hlt, ← hi, Array.getElem?_eq_getElem hlt]

/-- The node, found or added. -/
def node (n : Node) : TM Atom := do
  let t ← table
  match t.idx[n]? with
  | some i => if t.nodes[i]? = some n then pure (.v i) else push n
  | none => push n

/-! ## Simplifying constructors -/

/-- The value is 0 or 1. -/
def isBool (t : Tab) : Nat → Atom → Bool
  | _, .k v => v ≤ 1
  | 0, _ => false
  | d + 1, x =>
    match t.get x with
    | some (.bin op a b) =>
      match op with
      | .eq | .ne | .ltu | .leu | .lts | .les | .set => true
      | .and => isBool t d a || isBool t d b
      | .or | .xor | .mul => isBool t d a && isBool t d b
      | _ => false
    | _ => false

def BinOp.comm : BinOp → Bool
  | .add | .mul | .or | .and | .xor | .eq | .ne | .set => true
  | _ => false

/-- Results that need no new node, whatever the operands are. -/
def simpSame : BinOp → Atom → Option Atom
  | .eq, _ | .leu, _ | .les, _ => some (.k 1)
  | .ne, _ | .ltu, _ | .lts, _ | .sub, _ | .xor, _ | .cmp8, _ => some (.k 0)
  | .and, x | .or, x => some x
  | _, _ => none

/-- ... with a constant on the right ... -/
def simpRight (op : BinOp) (x : Atom) (c : UInt64) : Option Atom :=
  match op with
  | .ltu => if c = 0 then some (.k 0) else none
  | .leu => if c = 0xFFFFFFFFFFFFFFFF then some (.k 1) else none
  | .or | .xor | .add | .sub => if c = 0 then some x else none
  | .shl | .shr | .sar => if c &&& 63 = 0 then some x else none
  | .mul => if c = 0 then some (.k 0) else if c = 1 then some x else none
  | .and => if c = 0 then some (.k 0) else if c = 0xFFFFFFFFFFFFFFFF then some x else none
  | _ => none

/-- ... and on the left. -/
def simpLeft (op : BinOp) (c : UInt64) : Option Atom :=
  match op with
  | .leu => if c = 0 then some (.k 1) else none
  | .ltu => if c = 0xFFFFFFFFFFFFFFFF then some (.k 0) else none
  | _ => none

/-- What a 0-or-1 value on the left allows. -/
def simpBool (op : BinOp) (x : Atom) (c : UInt64) : Option Atom :=
  match op with
  | .and => some (if c &&& 1 = 0 then .k 0 else x)
  | .eq => if c = 1 then some x else none
  | .ne => if c = 0 then some x else none
  | _ => none

/-- The comparison that holds when `op` does not. -/
def BinOp.negate : BinOp → Option (BinOp × Bool)
  | .eq => some (.ne, false) | .ne => some (.eq, false)
  | .ltu => some (.leu, true) | .leu => some (.ltu, true)
  | .lts => some (.les, true) | .les => some (.lts, true)
  | _ => none

/-- The value `x op c` is a comparison of other operands. -/
def rewriteCmp (t : Tab) (op : BinOp) (x : Atom) (c : UInt64) : Option (BinOp × Atom × Atom) :=
  match t.get x with
  | some (.bin o a b) =>
    if (op = .eq ∧ c = 0) ∨ (op = .ne ∧ c = 1) then
      match o.negate with
      | some (o', true) => some (o', b, a)
      | some (o', false) => some (o', a, b)
      | none => if op = .eq ∧ (o = .sub ∨ o = .xor) then some (.eq, a, b) else none
    else if op = .ne ∧ c = 0 ∧ (o = .sub ∨ o = .xor) then some (.ne, a, b)
    else none
  | _ => none

/-- `(a << 32) >> 32`. -/
def zextOf (t : Tab) (op : BinOp) (x : Atom) (c : UInt64) : Option Atom :=
  if op = .shr ∧ c = 32 then
    match t.get x with
    | some (.bin .shl a (.k s)) => if s = 32 then some a else none
    | _ => none
  else none

/-- `x op y` where only `y` may be a constant, or `op` cares which side one is on. -/
def mkBinN (again : BinOp → Atom → Atom → TM Atom) (op : BinOp) (x y : Atom) : TM Atom := do
  let t ← table
  match (if x = y then simpSame op x else none) with
  | some r => pure r
  | none =>
    match x, y with
    | .k c, y =>
      match simpLeft op c with
      | some r => pure r
      | none => node (.bin op (.k c) y)
    | x, .k c =>
      match simpRight op x c with
      | some r => pure r
      | none =>
        match (if isBool t 4 x then simpBool op x c else none) with
        | some r => pure r
        | none =>
          match zextOf t op x c with
          | some a => if isBool t 4 a then pure a else node (.un .zext32 a)
          | none =>
            match rewriteCmp t op x c with
            | some (o, a, b) => again o a b
            | none => node (.bin op x (.k c))
    | x, y => node (.bin op x y)

def mkBinC (again : BinOp → Atom → Atom → TM Atom) (op : BinOp) : Atom → Atom → TM Atom
  | .k a, .k b => pure (.k (op.eval a b))
  | .k a, .v m => if op.comm then mkBinN again op (.v m) (.k a) else mkBinN again op (.k a) (.v m)
  | .v n, y => mkBinN again op (.v n) y

/-- `x op y`, as `fx_tp_bin` folds it. -/
def mkBin : Nat → BinOp → Atom → Atom → TM Atom
  | 0 => mkBinC fun o a b => node (.bin o a b)
  | d + 1 => mkBinC (mkBin d)

def bin (op : BinOp) (x y : Atom) : TM Atom := mkBin 4 op x y

def mkUn (op : UnOp) (x : Atom) : TM Atom := do
  let t ← table
  match x with
  | .k a => pure (.k (op.eval a))
  | _ => if op = .zext32 && isBool t 4 x then pure x else node (.un op x)

/-! ## Facts -/

/-- What the tape's guards say about nodes: whether a value is other than zero, what it is, and
which comparisons `LEU(x, c)` hold. -/
structure Facts where
  truth : Std.HashMap Nat Bool := {}
  eqc : Std.HashMap Nat UInt64 := {}

/-- `V x ≠ 0` where `x` is `EQ(y, 0)` or `NE(y, 0)` says the same of `y`. -/
def stripZero (t : Tab) : Nat → Atom → Bool → Atom × Bool
  | 0, x, p => (x, p)
  | d + 1, x, p =>
    match t.get x with
    | some (.bin .ne a (.k c)) => if c = 0 then stripZero t d a p else (x, p)
    | some (.bin .eq a (.k c)) => if c = 0 then stripZero t d a (!p) else (x, p)
    | _ => (x, p)

def Facts.learn (t : Tab) (f : Facts) (x : Atom) (pol : Bool) : Facts :=
  match stripZero t 8 x pol with
  | (.k _, _) => f
  | (.v n, p) =>
    let f := { f with truth := f.truth.insert n p }
    match p, t.get (.v n) with
    | true, some (.bin .eq (.v m) (.k c)) => { f with eqc := f.eqc.insert m c }
    | _, _ => f

/-- Whether the value is other than zero, when that is known. -/
def Facts.decide (f : Facts) (t : Tab) (x : Atom) : Option Bool :=
  match stripZero t 8 x true with
  | (.k v, p) => some ((v != 0) == p)
  | (.v n, p) => (f.truth[n]?).map (· == p)

/-- The value, when it is known. -/
def Facts.value (f : Facts) (t : Tab) (x : Atom) : Option UInt64 :=
  match x with
  | .k v => some v
  | .v n =>
    match f.eqc[n]? with
    | some c => some c
    | none =>
      match f.decide t x with
      | some false => some 0
      | some true => if isBool t 4 x then some 1 else none
      | none => none

/-! ## Memory -/

inductive Cell where
  | k (b : UInt8)
  /-- Account byte `a` as it was. -/
  | src (a : Nat)
  /-- Account byte `a` as recorded, moved with window `w`. -/
  | srcx (a w : Nat)
  /-- Byte `i` of node `n`. -/
  | nd (n i : Nat)
  /-- Not known. -/
  | unk
  deriving DecidableEq, Repr, Inhabited

/-- A window: the bytes `[lo, hi)` as recorded are, on a run, at `d` further on. `root` is the
address value they move with, `r0` what it was, `d` its difference from that. They lie within
`[zlo, zhi)`. `rep`: the first window that moves with it. -/
structure Win where
  root : Atom
  r0 : UInt64
  d : Atom
  lo : Nat
  hi : Nat
  zlo : Nat
  zhi : Nat
  wrote : Bool
  rep : Nat
  deriving Repr, Inhabited

/-- A window that never moves, and stands for fixed places. -/
def Win.fixedAt (W : Win) : Bool := W.zlo = W.lo ∧ W.zhi = W.hi

/-- A call of the tape, its operands in the table. `at'`: the value number of its `r0`. -/
structure CanonCall where
  spec : CallSpec
  at' : Nat
  regs : Array Atom
  ins : Array Atom
  deriving Inhabited

/-- What holds for the whole check. -/
structure XEnv where
  Ps : Array Prog
  facts : Facts
  wins : Array Win
  calls : Array CanonCall
  T : FissionCert.Shape
  /-- The first so many nodes are the tape's. -/
  tapeNodes : Nat := 0

/-- An accounts' byte that was not written: known from the shape, or what it was. -/
def XEnv.org (X : XEnv) (a : Nat) : Cell := match X.T.known a with
  | some b => .k b
  | none => .src a

structure FrameA where
  r6 : Option Atom
  r7 : Option Atom
  r8 : Option Atom
  r9 : Option Atom
  r10 : Option Atom
  ret : Nat
  deriving Repr, Inhabited, DecidableEq

structure XSt where
  pc : Nat
  regs : Array (Option Atom)
  frames : Array FrameA := #[]
  stack : Std.HashMap Nat Cell := {}
  /-- Stack bytes from here on that `stack` does not name are not known. -/
  stk0 : Nat
  heap : Std.HashMap Nat Cell := {}
  /-- Input bytes that belong to no account, by input offset: a program may use them as it likes
  until it returns. -/
  pad : Std.HashMap Nat Cell := {}
  /-- Account bytes written at fixed places. -/
  fixed : Std.HashMap Nat Cell := {}
  /-- Account bytes written through windows, by recorded address: the window's `rep`, the byte. -/
  moved : Std.HashMap Nat (Nat × Cell) := {}
  /-- Units charged, but for what depends on values: `(x, h)` in `hops` is `h` more when `x` is 0,
  and an `x` in `calls` is `x` more. -/
  used : Nat := 0
  hops : List (Atom × Nat) := []
  calls : List Atom := []
  /-- The return data, when it is known, and the program that set it. -/
  ret : Option (List Cell) := some []
  retPid : ByteArray := .empty

/-- A program after an instruction: it goes on, or it has ended. -/
inductive Next where
  | go (τ : XSt)
  | done (τ : XSt)

/-- What holds for one instruction. -/
structure FEnv where
  X : XEnv
  P : Prog
  pi : Nat
  f : Frame
  cx : Sym.Ctx
  /-- What an inner call (`sol_invoke_signed_rust`, or not) does. -/
  cpi : XSt → Bool → TM Next
  /-- The program's address. -/
  self : ByteArray
  /-- How deep in calls it is. -/
  height : Nat := 1

def XSt.reg (τ : XSt) (r : Reg) : TM Atom :=
  match τ.regs.getD r.toNat none with
  | some x => pure x
  | none => fail s!"unknown register {r.toNat} at {τ.pc}"

def XSt.put (τ : XSt) (r : Reg) (x : Atom) : XSt := { τ with regs := τ.regs.set! r.toNat (some x) }

inductive Place where
  | flat (r : Rgn) (o : Nat)
  | win (w a : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- `x` as another value plus a constant. -/
def stripAdd (t : Tab) : Nat → Atom → UInt64 → Atom × UInt64
  | 0, x, c => (x, c)
  | d + 1, x, c =>
    match t.get x with
    | some (.bin .add a (.k b)) => stripAdd t d a (c + b)
    | some (.bin .sub a (.k b)) => stripAdd t d a (c - b)
    | _ => (x, c)

/-- The window an access of `len` bytes at `x + off` goes through, and where it was recorded. -/
def findWin (F : FEnv) (t : Tab) (x : Atom) (off : UInt64) (len : Nat) (wr : Bool) :
    Option (Nat × Nat × Nat) :=
  let (root, c) := stripAdd t 24 x off
  (List.range F.X.wins.size).findSome? fun w =>
    let W := F.X.wins[w]!
    if W.root = root then
      let j := (W.r0 + c - 0x400000000).toNat
      match F.f.lay j, F.f.lay (j + (len - 1)) with
      | some a, some b =>
        if b = a + (len - 1) ∧ 0 < len ∧ W.lo ≤ a ∧ a + len ≤ W.hi ∧ (wr = false ∨ W.wrote ∨ W.fixedAt)
        then some (w, a, j) else none
      | _, _ => none
    else none

/-- Where an access goes, what its address register holds from then on, and the address when it is
a constant. -/
def place (F : FEnv) (τ : XSt) (x : Atom) (off : UInt64) (len : Nat) (wr : Bool)
    (region : UInt64 → Option (Rgn × Nat)) : TM (Place × Atom × Option UInt64) := do
  let t ← table
  let flat (v : UInt64) : TM (Place × Atom × Option UInt64) :=
    match region (v + off) with
    | some (r, o) => pure (.flat r o, .k v, some (v + off))
    | none => fail s!"fault at {τ.pc}: address {v + off}"
  match x with
  | .k v => flat v
  | .v _ =>
    match findWin F t x off len wr with
    | some (w, a, j) =>
      if F.X.wins[w]!.fixedAt then pure (.flat .input j, x, some (0x400000000 + j.toUInt64))
      else pure (.win w a, x, none)
    | none =>
      match F.X.facts.value t x with
      | some v => flat v
      | none => fail s!"address not known at {τ.pc}: {repr (t.get x)}"

/-- No window (that is written, or `all`) can reach account byte `a`. -/
def clearOf (X : XEnv) (all : Bool) (a : Nat) : Bool :=
  X.wins.all fun W => (!all && !W.wrote) || a < W.zlo || W.zhi ≤ a || W.fixedAt

def readCell (F : FEnv) (τ : XSt) : Place → Nat → Except String Cell
  | .flat .stack o, i =>
    .ok (match τ.stack[o + i]? with | some c => c | none => if o + i < τ.stk0 then .k 0 else .unk)
  | .flat .heap o, i => .ok ((τ.heap[o + i]?).getD (.k 0))
  | .flat .rodata o, i => .ok (.k (F.P.ro.get! (o + i)))
  | .flat (.ext _) _, _ => .error "region"
  | .flat .input o, i =>
    match F.f.lay (o + i) with
    | none => .ok ((τ.pad[o + i]?).getD (.k (F.f.base.get! (o + i))))
    | some a =>
      if clearOf F.X false a then .ok ((τ.fixed[a]?).getD (F.X.org a))
      else .error s!"byte {a} is in reach of a window at {τ.pc}"
  | .win w a, i =>
    match τ.moved[a + i]? with
    | some (v, c) => if v = F.X.wins[w]!.rep then .ok c else .error "two windows on one byte"
    | none => .ok (.srcx (a + i) (F.X.wins[w]!.rep))

def writeCell (F : FEnv) (τ : XSt) (p : Place) (i : Nat) (c : Cell) : Except String XSt :=
  match p with
  | .flat .stack o => .ok { τ with stack := τ.stack.insert (o + i) c }
  | .flat .heap o => .ok { τ with heap := τ.heap.insert (o + i) c }
  | .flat .input o =>
    match F.f.lay (o + i) with
    | none => .ok { τ with pad := τ.pad.insert (o + i) c }
    | some a =>
      if clearOf F.X true a then .ok { τ with fixed := τ.fixed.insert a c }
      else .error s!"store to byte {a}, in reach of a window, at {τ.pc}"
  | .flat _ _ => .error "store region"
  | .win w a =>
    match τ.moved[a + i]? with
    | some (v, _) =>
      if v = F.X.wins[w]!.rep then .ok { τ with moved := τ.moved.insert (a + i) (v, c) }
      else .error "two windows on one byte"
    | none => .ok { τ with moved := τ.moved.insert (a + i) (F.X.wins[w]!.rep, c) }

def readCells (F : FEnv) (τ : XSt) (p : Place) (i : Nat) : Nat → Except String (List Cell)
  | 0 => .ok []
  | n + 1 => do return (← readCell F τ p i) :: (← readCells F τ p (i + 1) n)

/-- Write the cells `cs` from byte `i` of `p` on. -/
def writeCells (F : FEnv) (p : Place) : Nat → List Cell → XSt → Except String XSt
  | _, [], τ => .ok τ
  | i, c :: cs, τ => do writeCells F p (i + 1) cs (← writeCell F τ p i c)

/-! ## Words of cells -/

/-- Where byte `i` of a value comes from, when shifts, masks and ORs only moved it there. -/
def byteFrom (t : Tab) : Nat → Atom → Nat → Option Cell
  | _, .k v, i => if i < 8 then some (.k (byteOf v i)) else some (.k 0)
  | 0, _, _ => none
  | d + 1, .v n, i =>
    if 8 ≤ i then some (.k 0) else
    match t.nodes[n]? with
    | some (.load w a) => if i < w.bytes.toNat then some (.src (a + i)) else some (.k 0)
    | some (.bin .shr a (.k s)) =>
      if s &&& 7 = 0 ∧ s ≤ 56 then byteFrom t d a (i + s.toNat / 8) else none
    | some (.bin .shl a (.k s)) =>
      if s &&& 7 = 0 ∧ s ≤ 56 then
        if i < s.toNat / 8 then some (.k 0) else byteFrom t d a (i - s.toNat / 8)
      else none
    | some (.bin .and a (.k m)) =>
      if byteOf m i = 0 then some (.k 0) else if byteOf m i = 0xFF then byteFrom t d a i else none
    | some (.bin .or a b) =>
      match byteFrom t d a i, byteFrom t d b i with
      | some (.k 0), some q => some q
      | some p, some (.k 0) => some p
      | _, _ => none
    | some (.un .zext32 a) => if i < 4 then byteFrom t d a i else some (.k 0)
    | _ => none

/-- The cell of byte `i` of a stored value. -/
def storeCell (F : FEnv) (t : Tab) (x : Atom) (i : Nat) : Cell :=
  match x with
  | .k v => .k (byteOf v i)
  | .v n =>
    match t.nodes[n]? with
    | some (.loadx w a d) =>
      if i < w.bytes.toNat then
        match (List.range F.X.wins.size).find? fun w' =>
            F.X.wins[w']!.d = d ∧ F.X.wins[w']!.rep = w' ∧ F.X.wins[w']!.lo ≤ a ∧ a + w.bytes.toNat ≤ F.X.wins[w']!.hi with
        | some w' => .srcx (a + i) w'
        | none => .nd n i
      else .nd n i
    | _ =>
      match byteFrom t 10 x i with
      | some (.src a) => .src a
      | _ => .nd n i

/-- Where byte `i` (of eight) of a value comes from: a constant, a byte of the accounts, or a byte of a value that is not
made by moving bytes about. Unlike `storeCell` it looks through a value that is only partly known. -/
def wholeByte (F : FEnv) (t : Tab) : Nat → Atom → Nat → Cell
  | 0, x, i => storeCell F t x i
  | d + 1, x, i =>
    match byteFrom t 10 x i with
    | some c => c
    | none => match t.get x with
      | some (.bin .shr a (.k s)) => if (s &&& 7 = 0 ∧ s ≤ 56) ∧ i + s.toNat / 8 < 8 then wholeByte F t d a (i + s.toNat / 8) else storeCell F t x i
      | some (.bin .shl a (.k s)) => if (s &&& 7 = 0 ∧ s ≤ 56) ∧ s.toNat / 8 ≤ i then wholeByte F t d a (i - s.toNat / 8) else storeCell F t x i
      | some (.bin .and a (.k m)) => if byteOf m i = 0xFF then wholeByte F t d a i else storeCell F t x i
      | some (.bin .or a b) => if byteFrom t 10 a i = some (.k 0) then wholeByte F t d b i else if byteFrom t 10 b i = some (.k 0) then wholeByte F t d a i else storeCell F t x i
      | _ => storeCell F t x i

/-- The same for a cell. -/
def wholeCell (F : FEnv) (t : Tab) : Cell → Cell
  | .nd n i => if i < 8 then wholeByte F t 12 (.v n) i else .nd n i
  | c => c

/-- `cs` is `e, e + 1, …` for as long as it is: the number of cells after the first that follow it. -/
def runLen : Cell → List Cell → Nat
  | .src a, .src b :: l => if b = a + 1 then runLen (.src b) l + 1 else 0
  | .srcx a w, .srcx b v :: l => if b = a + 1 ∧ v = w then runLen (.srcx b v) l + 1 else 0
  | .nd n i, .nd m j :: l => if m = n ∧ j = i + 1 then runLen (.nd m j) l + 1 else 0
  | _, _ => 0

def pow2Below (m : Nat) : MemWidth := if m ≥ 8 then .b8 else if m ≥ 4 then .b4 else if m ≥ 2 then .b2 else .b1

def maskOf (m : Nat) : UInt64 := if m ≥ 8 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< (8 * m).toUInt64) - 1

/-- The first piece of a run of cells: how many it covers, and its value. -/
def piece (F : FEnv) (c : Cell) (rest : List Cell) : TM (Nat × Atom) :=
  let m := runLen c rest + 1
  match c with
  | .src a => do
    let w := pow2Below m
    return (w.bytes.toNat, ← node (.load w a))
  | .srcx a w' => do
    let w := pow2Below m
    return (w.bytes.toNat, ← node (.loadx w a F.X.wins[w']!.d))
  | .nd n i => do
    let x ← pick (i = 0) (pure (.v n)) (bin .shr (.v n) (.k (8 * i).toUInt64))
    let x ← pick (i + m < 8) (bin .and x (.k (maskOf m))) (pure x)
    return (m, x)
  | .k b => return (1, .k b.toUInt64)
  | .unk => fail "value of a byte that is not known"

def orTo (acc : Option Atom) (x : Atom) : TM Atom :=
  match acc with
  | none => pure x
  | some a => bin .or a x

/-- The word whose bytes from `k` on are `cs`, ORed to `acc` and (constant bytes) `con`. -/
def assemble (F : FEnv) : Nat → List Cell → Nat → Option Atom → UInt64 → TM Atom
  | 0, _, _, _, _ => fail "assemble"
  | _ + 1, [], _, acc, con =>
    match acc with
    | none => pure (.k con)
    | some a => if con = 0 then pure a else bin .or a (.k con)
  | fuel + 1, c :: cs, k, acc, con =>
    match c with
    | .k b => assemble F fuel cs (k + 1) acc (con ||| (b.toUInt64 <<< (8 * k).toUInt64))
    | _ => do
      let (m, x) ← piece F c cs
      let x ← pick (k = 0) (pure x) (bin .shl x (.k (8 * k).toUInt64))
      let a ← orTo acc x
      assemble F fuel (cs.drop (m - 1)) (k + m) (some a) con

/-- The value of up to eight cells. -/
def word (F : FEnv) (cs : List Cell) : TM Atom :=
  match cs with
  | .nd n 0 :: rest =>
    if runLen (.nd n 0) rest = rest.length then
      if rest.length = 7 then pure (.v n) else bin .and (.v n) (.k (maskOf cs.length))
    else assemble F 9 cs 0 none 0
  | _ => assemble F 9 cs 0 none 0

/-! ## Instructions -/

def isDiv : AluOp → Bool
  | .div | .mod | .sdiv | .smod => true
  | _ => false

def isSigned : AluOp → Bool
  | .sdiv | .smod => true
  | _ => false

/-- A division by a value the facts say is not zero and, signed, does not overflow. -/
def divGuard (X : XEnv) (w32 : Bool) (op : AluOp) (a b : Atom) : TM Unit := do
  let a ← pick w32 (mkUn .zext32 a) (pure a)
  let b ← pick w32 (mkUn .zext32 b) (pure b)
  let t ← table
  ensure (X.facts.decide t b = some true) "divisor not known to be other than zero"
  if isSigned op then
    let x ← bin .eq a (.k (if w32 then 0x80000000 else 0x8000000000000000))
    let y ← bin .eq b (.k (if w32 then 0xFFFFFFFF else 0xFFFFFFFFFFFFFFFF))
    let z ← bin .and x y
    let t ← table
    ensure (X.facts.decide t z = some false) "signed division may overflow"

def ext32 (v2 : Bool) (x : Atom) : TM Atom := mkUn (if v2 then .zext32 else .sext32) x

/-- The divisor an immediate stands for. -/
def divImm (narrow : Bool) (b : Atom) : TM Atom :=
  match narrow, b with
  | true, .k v => pure (.k (zext32 v))
  | true, _ => fail "division immediate"
  | false, _ => pure b

def alu64 (X : XEnv) (ver : Version) (imm : Bool) (op : AluOp) (a b : Atom) : TM Atom :=
  match op with
  | .mov => pure b
  | .add => bin .add a b
  | .sub => if imm && ver.swapSubImm then bin .sub b a else bin .sub a b
  | .mul => bin .mul a b
  | .or => bin .or a b
  | .and => bin .and a b
  | .xor => bin .xor a b
  | .lsh => bin .shl a b
  | .rsh => bin .shr a b
  | .arsh => bin .sar a b
  | .neg => mkUn .neg a
  | .hor64 => match b with
    | .k v => bin .or a (.k (zext32 v <<< 32))
    | _ => fail "hor64"
  | .uhmul => match imm, b with
    | true, .k v => bin .umulh a (.k (zext32 v))
    | true, _ => fail "uhmul"
    | false, _ => bin .umulh a b
  | .shmul => bin .smulh a b
  | .div | .mod | .sdiv | .smod => do
    let b ← divImm (imm && ver.enablePqr && !isSigned op) b
    divGuard X false op a b
    bin (match op with | .div => .div | .mod => .mod | .sdiv => .sdiv | _ => .smod) a b

def alu32 (X : XEnv) (ver : Version) (imm : Bool) (op : AluOp) (a b : Atom) : TM Atom :=
  match op with
  | .add => do ext32 ver.explicitSignExt (← bin .add a b)
  | .sub => do ext32 ver.explicitSignExt (← pick (imm && ver.swapSubImm) (bin .sub b a) (bin .sub a b))
  | .mul => do ext32 (ver.enablePqr || ver.explicitSignExt) (← bin .mul a b)
  | .or => do mkUn .zext32 (← bin .or a b)
  | .and => do mkUn .zext32 (← bin .and a b)
  | .xor => do mkUn .zext32 (← bin .xor a b)
  | .mov => mkUn (if !imm && ver.explicitSignExt then .sext32 else .zext32) b
  | .neg => do mkUn .zext32 (← mkUn .neg a)
  | .lsh => bin .shl32 a b
  | .rsh => bin .shr32 a b
  | .arsh => bin .sar32 a b
  | .div | .mod | .sdiv | .smod => do
    divGuard X true op a b
    bin (match op with | .div => .div32 | .mod => .mod32 | .sdiv => .sdiv32 | _ => .smod32) a b
  | .uhmul | .shmul | .hor64 => fail "32-bit operation"

def alu (X : XEnv) (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : Atom) : TM Atom :=
  match a, b with
  | .k x, .k y =>
    match (if w32 then evalAlu32 ver op imm x y else evalAlu64 ver op imm x y) with
    | some v => pure (.k v)
    | none => fail "division fault"
  | _, _ => if w32 then alu32 X ver imm op a b else alu64 X ver imm op a b

def endian (k : EndianKind) (a : Atom) : TM Atom :=
  match k with
  | .le16 => bin .and a (.k 0xFFFF)
  | .le32 => mkUn .zext32 a
  | .le64 => pure a
  | .be16 => mkUn .bswap16 a
  | .be32 => mkUn .bswap32 a
  | .be64 => mkUn .bswap64 a

def condSigned : JmpCond → Bool
  | .sgt | .sge | .slt | .sle => true
  | _ => false

/-- A branch condition as a value that is 0 or 1. -/
def cond (w32 : Bool) (c : JmpCond) (a b : Atom) : TM Atom := do
  let a ← pick w32 (mkUn (if condSigned c then .sext32 else .zext32) a) (pure a)
  let b ← pick w32 (mkUn (if condSigned c then .sext32 else .zext32) b) (pure b)
  match c with
  | .eq => bin .eq a b
  | .ne => bin .ne a b
  | .set => bin .set a b
  | .gt => bin .ltu b a
  | .ge => bin .leu b a
  | .lt => bin .ltu a b
  | .le => bin .leu a b
  | .sgt => bin .lts b a
  | .sge => bin .les b a
  | .slt => bin .lts a b
  | .sle => bin .les a b

/-- It gives a value whatever its operands are. -/
def neverFaults (w32 : Bool) (op : AluOp) : Bool :=
  !(isDiv op || (w32 && (op == .uhmul || op == .shmul || op == .hor64)))

/-- The register that an instruction sets to something that is not known, for it cannot fail and what it computes from is not known. -/
def blurs (τ : XSt) : Insn → Option Reg
  | .alu64Imm op d _ => if op ≠ .mov ∧ neverFaults false op = true ∧ τ.regs.getD d.toNat none = none then some d else none
  | .alu32Imm op d _ => if op ≠ .mov ∧ neverFaults true op = true ∧ τ.regs.getD d.toNat none = none then some d else none
  | .alu64Reg op d s => if neverFaults false op = true ∧ ((op ≠ .mov ∧ τ.regs.getD d.toNat none = none) ∨ τ.regs.getD s.toNat none = none) then some d else none
  | .alu32Reg op d s => if neverFaults true op = true ∧ ((op ≠ .mov ∧ τ.regs.getD d.toNat none = none) ∨ τ.regs.getD s.toNat none = none) then some d else none
  | _ => none

/-- An instruction that only computes, on registers alone. -/
def aluStep (F : FEnv) (i : Insn) (τ : XSt) : TM XSt :=
  match blurs τ i with
  | some d => pure { τ with regs := τ.regs.set! d.toNat none }
  | none =>
  match i with
  | .alu64Imm op d imm => do
    if op = .mov then return τ.put d (.k (sext32To64 imm))
    return τ.put d (← alu F.X F.P.p.version false true op (← τ.reg d) (.k (sext32To64 imm)))
  | .alu64Reg op d s => do
    if op = .mov then return τ.put d (← τ.reg s)
    return τ.put d (← alu F.X F.P.p.version false false op (← τ.reg d) (← τ.reg s))
  | .alu32Imm op d imm => do
    if op = .mov then return τ.put d (← alu F.X F.P.p.version true true op (.k 0) (.k (sext32To64 imm)))
    return τ.put d (← alu F.X F.P.p.version true true op (← τ.reg d) (.k (sext32To64 imm)))
  | .alu32Reg op d s => do
    if op = .mov then return τ.put d (← alu F.X F.P.p.version true false op (.k 0) (← τ.reg s))
    return τ.put d (← alu F.X F.P.p.version true false op (← τ.reg d) (← τ.reg s))
  | _ => fail "not arithmetic"

/-- It only computes, cannot fault and leaves the frame pointer alone. -/
def hopInsn : Insn → Bool
  | .alu64Imm op d _ | .alu64Reg op d _ | .alu32Imm op d _ | .alu32Reg op d _ =>
    !(isDiv op || op == .uhmul || op == .shmul || 10 ≤ d.toNat)
  | _ => false

def hopInsns (p : VerifiedProgram) (pc : Nat) : Nat → Option (List Insn)
  | 0 => some []
  | n + 1 =>
    match p.insns[pc]!, hopInsns p (pc + 1) n with
    | some i, some l => if hopInsn i then some (i :: l) else none
    | _, _ => none

/-- The instructions a short forward branch skips, when they only compute and cannot fault: the
recorder makes such a branch a choice between two values (`fx_hop`). -/
def hopOf (p : VerifiedProgram) (pc : Nat) (off : Int16) : List Insn :=
  let n := off.toInt
  if 1 ≤ n ∧ n ≤ 4 ∧ pc + n.toNat < p.numSlots then (hopInsns p (pc + 1) n.toNat).getD [] else []

/-- `ot` when `n` is 1, `of` when it is 0. -/
def chooseOne (n : Atom) (ot of : Option Atom) : TM (Option Atom) :=
  if ot = of then pure ot else
    match ot, of with
    | some a, some b => do
      let d ← bin .sub a b
      let m ← bin .mul n d
      some <$> bin .add b m
    | _, _ => pure none

/-- Register by register. -/
def choose (n : Atom) : List (Option Atom) → List (Option Atom) → TM (List (Option Atom))
  | ot :: ts, of :: fs => do
    let r ← chooseOne n ot of
    return r :: (← choose n ts fs)
  | _, _ => pure []

def branch (F : FEnv) (τ : XSt) (w32 : Bool) (c : JmpCond) (a b : Atom) (off : Int16) : TM Next := do
  let to (taken : Bool) : Next :=
    .go { τ with used := τ.used + 1, pc := if taken then jumpTargetPc τ.pc off else τ.pc + 1 }
  match a, b with
  | .k x, .k y => return to (if w32 then evalJcc32 c x y else evalJcc64 c x y)
  | _, _ =>
    let n ← cond w32 c a b
    match hopOf F.P.p τ.pc off with
    | [] =>
      let t ← table
      match F.X.facts.decide t n with
      | some taken => return to taken
      | none => fail s!"branch at {τ.pc} not decided: {repr (t.get n)}"
    | i :: l' =>
      let l := i :: l'
      let u ← l.foldlM (fun τ i => aluStep F i τ) τ
      let rs ← choose n τ.regs.toList u.regs.toList
      return .go { τ with
        used := τ.used + 1, pc := τ.pc + 1 + l.length, regs := rs.toArray, hops := (n, l.length) :: τ.hops }

/-! ### Callees the tape re-runs -/

/-- The cells the callee reads hold what the tape says. -/
def sameIns (F : FEnv) (τ : XSt) (c : CanonCall) : List Nat → TM Bool
  | [] => pure true
  | i :: l =>
    match Sym.loadRegion F.cx c.spec.ins[i]!.1 c.spec.ins[i]!.2.1.bytes with
    | none => pure false
    | some (r, o) =>
      match readCells F τ (.flat r o) 0 c.spec.ins[i]!.2.1.bytes.toNat with
      | .error _ => pure false
      | .ok cs =>
        if .unk ∈ cs then pure false else do
          let x ← word F cs
          if x = c.ins[i]! then sameIns F τ c l else pure false

/-- The registers `as` hold the call's arguments `rs`, but for those that it does not use. -/
def argsAre (un : List Nat) (rs : List Atom) (as : List (Option Atom)) : Bool :=
  (List.range 5).all fun i => un.contains i || decide (as.getD i none = some (rs.getD i (.k 0)))

/-- The tape's call this one is, if it is one. -/
def findCall (F : FEnv) (τ : XSt) (tgt : Nat) (r10 : UInt64) (args : List (Option Atom)) : Nat → TM (Option Nat)
  | 0 => pure none
  | j + 1 =>
    let c := F.X.calls[j]!
    if c.spec.derive = none ∧ c.spec.entry = tgt ∧ c.spec.prog = F.pi ∧ c.spec.r10 = r10 ∧ argsAre c.spec.unread c.regs.toList args = true ∧ c.ins.size = c.spec.ins.size then do
      if ← sameIns F τ c (List.range c.spec.ins.size) then return some j
      findCall F τ tgt r10 args j
    else findCall F τ tgt r10 args j

/-! A re-run callee starts with `r0` and `r6` to `r9` zero, and with nothing in its frames; in the
program they hold whatever they held. The two runs agree when the callee reads none of that. What it
may read is found by following its code once for all inputs, with what is known of each register. -/

/-- What is known of a register: nothing, that both runs have the same value, or the value. -/
inductive AV where
  | undef
  | defd
  | const (v : UInt64)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A call the callee made and has not come back from: where it returns to, and the registers it gets back. -/
structure Ret where
  pc : Nat
  r6 : AV
  r7 : AV
  r8 : AV
  r9 : AV
  r10 : AV
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- What is known where the callee stands: of the registers, constants it has stored in its own
frames, by where they are, and its calls, the innermost first. -/
structure Abs where
  r : List AV
  c : List (UInt64 × UInt64) := []
  k : List Ret := []
  deriving DecidableEq, Hashable, Repr, Inhabited

def Abs.reg (A : Abs) (r : Reg) : AV := A.r.getD r.toNat .undef
def Abs.set (A : Abs) (r : Reg) (v : AV) : Abs := { A with r := A.r.set r.toNat v }

/-- What a callee is followed under: its frame, where its caller's caller stands, and the first
stack byte that is its own. -/
structure CalleeEnv where
  F : FEnv
  spec : CallSpec
  /-- The inputs' values, where they are constants. -/
  ins : Array Atom
  depth : Nat
  own : Nat
  /-- The callee returns nothing: what it leaves in `r0` means nothing. -/
  quiet : Bool
  /-- Ways through the callee that meet with other values in its registers are not joined. Of the constants
  that it stores in its frames only addresses are remembered then. -/
  fine : Bool

/-- The guest address of stack byte `o`. -/
def stackVa (cfg : AgaveConfig) (o : Nat) : Nat :=
  0x200000000 + (if cfg.enableStackFrameGaps then o / cfg.stackFrameSize * 2 * cfg.stackFrameSize + o % cfg.stackFrameSize else o)

/-- The callee's own stack bytes `[va, va + w)`, found by the machine's translation. -/
def ownAt (C : CalleeEnv) (va : UInt64) (w : MemWidth) : Option Nat :=
  match Sym.loadRegion C.F.cx va w.bytes, Sym.storeRegion C.F.cx va w.bytes with
  | some (.stack, o), some (.stack, o') =>
    if o = o' ∧ C.own ≤ o ∧ (List.range w.bytes.toNat).all fun i => va.toNat + i = stackVa C.F.P.p.cfg (o + i)
    then some o else none
  | _, _ => none

/-- A place the callee may stand at: how deep in its own calls, the program counter, what is known. -/
abbrev Stand := Nat × Nat × Abs

def overlaps (va : UInt64) (n : Nat) (vb : UInt64) : Bool := va.toNat < vb.toNat + 8 ∧ vb.toNat < va.toNat + n

/-- What a load from `va` gives. `none`: not followed. `some none`: the re-run stops there. -/
def absLoad (C : CalleeEnv) (A : Abs) (va : UInt64) (w : MemWidth) : Option (Option AV) :=
  match ownPlace C.F.P C.spec va w with
  | none => some none
  | some true =>
    if (ownAt C va w).isSome then
      some (some (if w = .b8 then match A.c.lookup va with | some v => .const v | none => .defd else .defd))
    else none
  | some false =>
    if 0x200000000 ≤ va ∧ cellIdx C.spec.outs va w = none then
      match cellIdx (C.spec.ins.map fun q => (q.1, q.2.1)) va w with
      | none => some none
      | some i => some (some (match C.ins.getD i (.v 0) with | .k v => .const v | .v _ => .defd))
    else some (some .defd)

def absStore (C : CalleeEnv) (A : Abs) (va : UInt64) (w : MemWidth) (v : AV) : Option (Option Abs) :=
  match ownPlace C.F.P C.spec va w with
  | none => some none
  | some true =>
    if (ownAt C va w).isSome ∧ va.toNat + 8 ≤ 0x300000000 then
      let c := A.c.filter fun q => !overlaps va w.bytes.toNat q.1
      some (some { A with c := match w, v with | .b8, .const x => if C.fine = false ∨ 0x100000000 ≤ x then (va, x) :: c else c | _, _ => c })
    else none
  | some false => some (some A)

def absAlu (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : AV) : Option (Option AV) :=
  if b = .undef ∨ (op ≠ .mov ∧ a = .undef) then
    -- of what is not known comes what is not known
    if neverFaults w32 op then some (some .undef) else none
  else if op = .mov ∧ w32 = false then some (some b)
  else match a, b with
    | .const x, .const y =>
      match (if w32 then evalAlu32 ver op imm x y else evalAlu64 ver op imm x y) with
      | some v => some (some (.const v))
      | none => some none
    | _, _ => some (some .defd)

/-- Where control may go from the instruction `i` at `pc` within one function, a call taken to
return. `none` at a return. -/
def flowOf (pc : Nat) : Insn → Option (List Nat)
  | .exit => none
  | .callSyscall _ | .callReg _ => some []
  | .ja off => some [jumpTargetPc pc off]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => some [jumpTargetPc pc off, pc + 1]
  | .lddw _ _ => some [pc + 2]
  | _ => some [pc + 1]

def flow (p : VerifiedProgram) (pc : Nat) : Option (List Nat) :=
  if pc ≥ p.numSlots then some [] else
  match p.insns[pc]! with
  | none => some []
  | some i => flowOf pc i

def reachPcs (p : VerifiedProgram) : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, m => m
  | _ + 1, [], m => m
  | n + 1, k :: l, m =>
    let (l, m) := ((flow p k).getD []).foldl (init := (l, m)) fun (l, m) q => if m.contains q then (l, m) else (q :: l, m.insert q)
    reachPcs p n l m

/-- From `pc` on, its function never returns: a panic, or an error on its way to one. A re-run that gets
there comes to nothing, whatever it does, since it stops at the first system call. -/
def noReturn (p : VerifiedProgram) (pc : Nat) : Bool :=
  let m := reachPcs p 4000 [pc] (({} : Std.HashSet Nat).insert pc)
  m.contains pc && m.toList.all fun k => match flow p k with
    | none => false
    | some l => l.all (m.contains ·)

def goOn (d pc : Nat) (A : Abs) (r : Reg) : Option (Option AV) → Option (List Stand)
  | none => none
  | some none => some []
  | some (some v) => some [(d, pc, A.set r v)]

def absBr (d pc : Nat) (A : Abs) (w32 : Bool) (c : JmpCond) (a b : AV) (off : Int16) : Option (List Stand) :=
  match a, b with
  | .undef, _ | _, .undef => none
  | .const x, .const y =>
    some [(d, if (if w32 then evalJcc32 c x y else evalJcc64 c x y) then jumpTargetPc pc off else pc + 1, A)]
  | _, _ => some [(d, jumpTargetPc pc off, A), (d, pc + 1, A)]

/-- The callee's 65,536 own bytes are all on the stack: what is one of its places is one of the machine's. -/
def roomOk (C : CalleeEnv) : Bool :=
  C.F.f.stack ≤ 2 ^ 30 && C.own + 65536 ≤ C.F.f.stack && C.spec.ownLo.toNat = stackVa C.F.P.p.cfg C.own &&
    (C.F.P.p.cfg.enableStackFrameGaps = false || (0 < C.F.P.p.cfg.stackFrameSize && C.own % C.F.P.p.cfg.stackFrameSize = 0))

def absSt (C : CalleeEnv) (d pc : Nat) (A : Abs) (w : MemWidth) (r : Reg) (off : Int16) (v : AV) : Option (List Stand) :=
  match A.reg r with
  | .const b =>
    if v = .undef then none else
    match absStore C A (b + offU off) w v with
    | none => none
    | some none => some []
    | some (some A') => some [(d, pc + 1, A')]
  -- anywhere among its places: nothing is known of what it has stored any more
  | .defd => if v = .undef ∨ roomOk C = false then none else some [(d, pc + 1, { A with c := [] })]
  | .undef => none

/-- What is known where a call in the callee starts, which returns to `pc`. -/
def Abs.enter (A : Abs) (f : UInt64) (pc : Nat) : Abs :=
  { r := [.undef, A.reg 1, A.reg 2, A.reg 3, A.reg 4, A.reg 5, .undef, .undef, .undef, .undef, .const f], c := A.c
    k := ⟨pc, A.reg 6, A.reg 7, A.reg 8, A.reg 9, A.reg 10⟩ :: A.k }

/-- ... and where the call `q` returns to, before which there were the calls `k`. What the callee had in its own
frame is forgotten. -/
def Abs.back (A : Abs) (q : Ret) (k : List Ret) : Abs :=
  { r := [A.reg 0, A.reg 1, A.reg 2, A.reg 3, A.reg 4, A.reg 5, q.r6, q.r7, q.r8, q.r9, q.r10], k := k
    c := A.c.filter fun e => match q.r10 with | .const f => e.1 < f | _ => true }

/-- Where the callee goes from the instruction `i` at `(d, pc)`, and with what. `none`: it is not
followed further. -/
def succsOf (C : CalleeEnv) (d pc : Nat) (A : Abs) : Insn → Option (List Stand)
  | .alu64Imm op r imm => goOn d (pc + 1) A r (absAlu C.F.P.p.version false true op (A.reg r) (.const (sext32To64 imm)))
  | .alu64Reg op r s => goOn d (pc + 1) A r (absAlu C.F.P.p.version false false op (A.reg r) (A.reg s))
  | .alu32Imm op r imm => goOn d (pc + 1) A r (absAlu C.F.P.p.version true true op (A.reg r) (.const (sext32To64 imm)))
  | .alu32Reg op r s => goOn d (pc + 1) A r (absAlu C.F.P.p.version true false op (A.reg r) (A.reg s))
  | .endian k r =>
    match A.reg r with
    | .undef => none
    | .defd => some [(d, pc + 1, A.set r .defd)]
    | .const v => some [(d, pc + 1, A.set r (.const (evalEndian k v)))]
  | .lddw r v => some [(d, pc + 2, A.set r (.const v))]
  | .ldx w r s off =>
    match A.reg s with
    | .const b => goOn d (pc + 1) A r (absLoad C A (b + offU off) w)
    -- what a re-run reads at an address it computes, the program reads there
    | .defd => some [(d, pc + 1, A.set r .defd)]
    | .undef => none
  | .stx w r s off => absSt C d pc A w r off (A.reg s)
  | .stImm w r off imm => absSt C d pc A w r off (.const (sext32To64 imm))
  | .ja off => some [(d, jumpTargetPc pc off, A)]
  | .jcc64Imm c r off imm =>
    if skipsDivision C.F.P.p pc c r off imm then
      match A.reg r with
      | .undef => none
      | _ => some [(d, pc + 1, A)]
    else absBr d pc A false c (A.reg r) (.const (sext32To64 imm)) off
  | .jcc64Reg c r s off => absBr d pc A false c (A.reg r) (A.reg s) off
  | .jcc32Imm c r off imm => absBr d pc A true c (A.reg r) (.const (sext32To64 imm)) off
  | .jcc32Reg c r s off => absBr d pc A true c (A.reg r) (A.reg s) off
  | .callImm tgt =>
    if noReturn C.F.P.p pc || noReturn C.F.P.p tgt then some [] else
    match A.reg 10 with
    | .const f =>
      if C.depth + d + 3 ≤ C.F.P.p.cfg.maxCallDepth then
        some [(d + 1, tgt, A.enter (f + callFrameBump C.F.P.p.version C.F.P.p.cfg) (pc + 1))]
      else none
    | _ => none
  | .exit =>
    match A.k with
    | [] => if (A.reg 0 = .undef ∧ C.quiet = false) ∨ (C.spec.rets.any fun r => decide (A.reg r = .undef)) = true then none else some []
    | q :: k => some [(d - 1, q.pc, A.back q k)]
  | .callSyscall _ | .callReg _ => some []

def succs (C : CalleeEnv) (d pc : Nat) (A : Abs) : Option (List Stand) :=
  if pc ≥ C.F.P.p.numSlots then some [] else
  match C.F.P.p.insns[pc]! with
  | none => some []
  | some i => succsOf C d pc A i

/-- `b` says no more than `a`. -/
def AV.le (a b : AV) : Bool := b = .undef || a = b || (b = .defd && a ≠ .undef)

def AV.join (a b : AV) : AV := if a = b then a else if a = .undef ∨ b = .undef then .undef else .defd

def Ret.le (p q : Ret) : Bool := p.pc = q.pc && p.r6.le q.r6 && p.r7.le q.r7 && p.r8.le q.r8 && p.r9.le q.r9 && p.r10.le q.r10

def Ret.join (p q : Ret) : Ret := ⟨p.pc, p.r6.join q.r6, p.r7.join q.r7, p.r8.join q.r8, p.r9.join q.r9, p.r10.join q.r10⟩

def leAll {α : Type} (le : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: m => le a b && leAll le l m
  | _, _ => false

/-- What holds under `A` holds under `B`. -/
def Abs.le (A B : Abs) : Bool := leAll AV.le A.r B.r && leAll Ret.le A.k B.k && B.c.all fun q => A.c.contains q

/-- What is known either way. -/
def Abs.join (A B : Abs) : Abs := { r := A.r.zipWith AV.join B.r, k := A.k.zipWith Ret.join B.k, c := B.c.filter fun q => A.c.contains q }

/-- Places the callee may stand at, with what is known there, by a number that tells apart what is not joined. -/
abbrev Stands := Std.HashMap (Nat × Nat × UInt64) Abs

def tagOf (fine : Bool) (A : Abs) : UInt64 :=
  let k := hash (A.k.map (·.pc))
  if fine then hash (k, A.r) else k

def standKey (C : CalleeEnv) (q : Stand) : Nat × Nat × UInt64 := (q.1, q.2.1, tagOf C.fine q.2.2)

/-- Where the callee may stand, from the places in the list on. Nothing, when there is a place it is not followed from:
to know less there would not help. -/
def explore (C : CalleeEnv) : Nat → List (Nat × Nat × UInt64) → Stands → Stands
  | 0, _, m => m
  | _ + 1, [], m => m
  | n + 1, k :: l, m =>
    match succs C k.1 k.2.1 (m.getD k default) with
    | none => {}
    | some qs =>
    let (l, m) := qs.foldl (init := (l, m)) fun (l, m) q =>
      let kq := standKey C q
      match m[kq]? with
      | none => (kq :: l, m.insert kq q.2.2)
      | some B => if q.2.2.le B then (l, m) else (kq :: l, m.insert kq (q.2.2.join B))
    explore C n l m

/-- The callee is never where the map does not have it. -/
def closed (C : CalleeEnv) (m : Stands) : Bool :=
  m.toList.all fun e =>
    match succs C e.1.1 e.1.2.1 e.2 with
    | none => false
    | some l => l.all fun q => match m[standKey C q]? with
      | none => false
      | some B => q.2.2.le B

/-- The cell `[va, va + w)` of the caller: a place outside the callee's frames. -/
def cellAt (C : CalleeEnv) (q : UInt64 × MemWidth) : Option (Rgn × Nat) :=
  match Sym.loadRegion C.F.cx q.1 q.2.bytes with
  | some (r, o) => if ownPlace C.F.P C.spec q.1 q.2 = some false ∧ (r ≠ .stack ∨ o + q.2.bytes.toNat ≤ C.own) then some (r, o) else none
  | none => none

def cellsApart (C : CalleeEnv) (p q : UInt64 × MemWidth) : Bool :=
  match cellAt C p, cellAt C q with
  | some (r, o), some (r', o') => r ≠ r' ∨ o + p.2.bytes.toNat ≤ o' ∨ o' + q.2.bytes.toNat ≤ o
  | _, _ => false

/-- The caller's cells: outputs apart from each other, inputs apart from outputs or the same. -/
def cellsOk (C : CalleeEnv) : Bool :=
  let outs := C.spec.outs.toList
  let ins := C.spec.ins.toList.map fun q => (q.1, q.2.1)
  outs.all (fun q => (cellAt C q).isSome ∧ Sym.storeRegion C.F.cx q.1 q.2.bytes = Sym.loadRegion C.F.cx q.1 q.2.bytes) &&
    ins.all (fun q => (cellAt C q).isSome) && decide (outs.Pairwise fun p q => cellsApart C p q = true) &&
    ins.all fun p => outs.all fun q => p = q ∨ cellsApart C p q

def avOf (un : List Nat) (args : List Atom) (i : Nat) : AV :=
  if un.contains i then .undef else
  match args.getD i (.k 0) with
  | .k v => .const v
  | .v _ => .defd

/-- Only `r1 .. r5` are results: the others a call gives back. -/
def retsOk (c : CallSpec) : Bool := c.rets.all fun r => decide (1 ≤ r.toNat ∧ r.toNat ≤ 5)

/-- The callee does in the program what its re-run does. -/
def calleeOk (C : CalleeEnv) (args : List Atom) : Bool :=
  let A : Abs := { r := [.undef, avOf C.spec.unread args 0, avOf C.spec.unread args 1, avOf C.spec.unread args 2, avOf C.spec.unread args 3, avOf C.spec.unread args 4, .undef, .undef, .undef, .undef, .const C.spec.r10] }
  let k := standKey C (0, C.spec.entry, A)
  -- a tick array's search has more than 100,000 ways through it; told apart more finely (`fine`) they are too many
  let m := explore C (if C.fine then 40000 else 200000) [k] (({} : Stands).insert k A)
  m[k]?.any (fun B => A.le B) && closed C m && cellsOk C && args.length = 5 && retsOk C.spec

/-- The registers `l` get the tape's values from number `i` on. -/
def putRets (i : Nat) : List Reg → Array (Option Atom) → TM (Array (Option Atom))
  | [], rs => pure rs
  | r :: l, rs => do
    let x ← node (.raw i)
    putRets (i + 1) l (rs.set! r.toNat (some x))

def applyCall (F : FEnv) (τ : XSt) (j : Nat) : TM XSt := do
  let c := F.X.calls[j]!
  let some (.stack, own) := Sym.loadRegion F.cx c.spec.ownLo 1 | fail "callee frame"
  let some (quiet, _) := [(false, false), (true, false), (false, true), (true, true)].find? fun q =>
      calleeOk { F := F, spec := c.spec, ins := c.ins, depth := τ.frames.size, own := own, quiet := q.1, fine := q.2 } c.regs.toList
    | fail s!"a callee that is not followed: {c.spec.entry}"
  let τ := { τ with
    stack := τ.stack.filter fun o _ => o < own
    stk0 := min τ.stk0 own }
  let τ ← putOuts F c.at' (List.range c.spec.outs.size) τ
  let r0 ← node (.raw c.at')
  let k ← node (.raw (c.at' + 1 + c.spec.nres))
  let rs := (List.range 6).foldl (fun a i => a.set! i none) τ.regs
  let rs ← putRets (c.at' + 1 + c.spec.outs.size) c.spec.rets (rs.set! 0 (if quiet then none else some r0))
  return { τ with regs := rs, pc := τ.pc + 1, used := τ.used + 1, calls := k :: τ.calls }
where
  /-- The callee's results, in its caller's cells. -/
  putOuts (F : FEnv) (at' : Nat) : List Nat → XSt → TM XSt
    | [], τ => pure τ
    | i :: l, τ => do
      let (va, w) := (F.X.calls[j]!).spec.outs[i]!
      let some (r, o) := Sym.storeRegion F.cx va w.bytes | fail "callee result"
      let x ← node (.raw (at' + 1 + i))
      let t ← table
      let τ ← ofExcept (writeCells F (.flat r o) 0 ((List.range w.bytes.toNat).map (storeCell F t x)) τ)
      putOuts F at' l τ

/-! ### System calls -/

/-- A register that a system call takes as an address or a length. -/
def pin (F : FEnv) (τ : XSt) (r : Reg) : TM (UInt64 × XSt) := do
  let x ← τ.reg r
  let t ← table
  match F.X.facts.value t x with
  | some v => return (v, τ.put r (.k v))
  | none => fail s!"argument not known at {τ.pc}"

/-- Cells whose values the facts give, as constants. -/
def concCells (F : FEnv) : Nat → List Cell → TM (List Cell)
  | 0, _ => fail "concCells"
  | _ + 1, [] => pure []
  | n + 1, cs => do
    let h := cs.take 8
    let x ← word F h
    let t ← table
    match F.X.facts.value t x with
    | some v => return (List.range h.length).map (fun i => .k (byteOf v i)) ++ (← concCells F n (cs.drop 8))
    | none => fail "bytes not known"

/-- The comparison of two runs of cells as a value whose low four bytes are the result
(`fx_memcmp_node`). With `short`, words that the facts say are equal add nothing to it. -/
def cmpWords (F : FEnv) (short : Bool) : Nat → List Cell → List Cell → TM Atom
  | 0, _, _ => fail "cmpWords"
  | _ + 1, [], _ => pure (.k 0)
  | n + 1, a, b => do
    let acc ← cmpWords F short n (a.drop 8) (b.drop 8)
    let a := a.take 8
    let b := b.take 8
    if a = b ∧ .unk ∉ a then return acc
    let x ← word F a
    let y ← word F b
    let e ← bin .eq x y
    let t ← table
    if short = true ∧ F.X.facts.decide t e = some true then return acc
    let c ← bin .cmp8 x y
    match c, acc with
    | .k v, _ => return (if v = 0 then acc else c)
    | _, .k 0 => return c
    | _, _ => do
      let z ← bin .eq c (.k 0)
      bin .add c (← bin .mul z acc)

/-- `[x, x + len)` and `[y, y + len)` lie apart. An address that is not a constant is one in the
input. -/
def farApart (len : UInt64) (x y : Option UInt64) : Bool :=
  match x, y with
  | some x, some y => len ≤ absDiffU64 x y
  | some x, none | none, some x => x.toNat + len.toNat ≤ 0x400000000
  | none, none => false

/-- `τ` after a memory call on `len` bytes that wrote nothing yet. -/
def XSt.charged (τ : XSt) (cost : Nat) : XSt := { τ with pc := τ.pc + 1, used := τ.used + 1 + cost }

/-- `sol_memcpy_` (`apart`) and `sol_memmove_`. -/
def sysCopy (F : FEnv) (far : Bool) (τ : XSt) : TM XSt := do
  let (len, τ) ← pin F τ 3
  let τ' := τ.charged (memOpCuCost len).toNat
  if len = 0 then return τ'.put 0 (.k 0)
  let (s, _, sa) ← place F τ (← τ.reg 2) 0 len.toNat false (Sym.readRegion F.cx · len)
  let (d, _, da) ← place F τ (← τ.reg 1) 0 len.toNat true (Sym.writeRegion F.cx · len)
  ensure (far = false ∨ farApart len da sa = true) "overlapping copy"
  let cs ← ofExcept (readCells F τ s 0 len.toNat)
  return (← ofExcept (writeCells F d 0 cs τ')).put 0 (.k 0)

/-- `sol_memset_`. -/
def sysSet (F : FEnv) (τ : XSt) : TM XSt := do
  let (len, τ) ← pin F τ 3
  let τ' := τ.charged (memOpCuCost len).toNat
  if len = 0 then return τ'.put 0 (.k 0)
  let (d, _, _) ← place F τ (← τ.reg 1) 0 len.toNat true (Sym.writeRegion F.cx · len)
  let b ← bin .and (← τ.reg 2) (.k 0xFF)
  let t ← table
  return (← ofExcept (writeCells F d 0 (List.replicate len.toNat (storeCell F t b 0)) τ')).put 0 (.k 0)

/-- A constant, or one of the first `n` nodes. -/
def Atom.isTape (n : Nat) : Atom → Bool
  | .k _ => true
  | .v i => i < n

/-- What a comparison of the cells `a` and `b` leaves in the low four bytes of a value. -/
def cmpValue (F : FEnv) (a b : List Cell) : TM Atom :=
  if a.length ≤ 64 then do
    -- a tape may have guarded the comparison as one value, or its words
    let c ← cmpWords F false 9 a b
    if c.isTape F.X.tapeNodes then return c else cmpWords F true 9 a b
  else if a = b ∧ .unk ∉ a then pure (.k 0)
  else do cmpWords F true (a.length / 8 + 2) (← concCells F (a.length / 8 + 2) a) (← concCells F (a.length / 8 + 2) b)

/-- `sol_memcmp_`. -/
def sysCmp (F : FEnv) (τ : XSt) : TM XSt := do
  let (len, τ) ← pin F τ 3
  let τ' := τ.charged (memOpCuCost len).toNat
  ensure (len ≠ 0) "empty comparison"
  let (p, _, _) ← place F τ (← τ.reg 1) 0 len.toNat false (Sym.readRegion F.cx · len)
  let (q, _, _) ← place F τ (← τ.reg 2) 0 len.toNat false (Sym.readRegion F.cx · len)
  let (out, _) ← pin F τ 4
  let some (r, o) := Sym.writeRegion F.cx out 4 | fail "comparison result"
  ensure ((r = .stack ∨ r = .heap) ∧ o % 4 = 0) "comparison result"
  let a ← ofExcept (readCells F τ p 0 len.toNat)
  let b ← ofExcept (readCells F τ q 0 len.toNat)
  let v ← cmpValue F a b
  let t ← table
  return (← ofExcept (writeCells F (.flat r o) 0 ((List.range 4).map (storeCell F t v)) τ')).put 0 (.k 0)

/-- The bytes, when all of them are constants. -/
def constBytes : List Cell → Option (List UInt8)
  | [] => some []
  | .k b :: cs => (constBytes cs).map (b :: ·)
  | _ => none

/-- Every byte is below 128: known, or the guards say that no word of them has a high bit. -/
def ascii (F : FEnv) : Nat → List Cell → TM Bool
  | _, [] => pure true
  | 0, _ => pure false
  | n + 1, cs => do
    let x ← word F (cs.take 8)
    let y ← bin .and x (.k 0x8080808080808080)
    let t ← table
    if F.X.facts.decide t y = some false then ascii F n (cs.drop 8) else pure false

/-- `sol_log_` of valid UTF-8, that is, of constants that are, or of ASCII: nothing of it can be seen
but its cost. Other bytes make the call fail. -/
def sysLog (F : FEnv) (τ : XSt) : TM XSt := do
  let (ptr, τ) ← pin F τ 1
  let (len, τ) ← pin F τ 2
  let some (r, o) := Sym.readRegion F.cx ptr len | fail "log fault"
  let cs ← ofExcept (readCells F τ (.flat r o) 0 len.toNat)
  ensure (len ≠ 0) "log of nothing"
  match constBytes cs with
  | some bytes => ensure (isValidUtf8Slice ⟨bytes.toArray⟩ 0 len.toNat = true) "log of invalid text"
  | none =>
    let b ← ascii F cs.length cs
    ensure (b = true) "log of bytes that may be no text"
  return (τ.charged (Sym.logCost len).toNat).put 0 (.k 0)

/-- `sol_log_pubkey` of 32 bytes that can be read. -/
def sysLogPubkey (F : FEnv) (τ : XSt) : TM XSt := do
  let (ptr, τ) ← pin F τ 1
  let some _ := Sym.readRegion F.cx ptr 32 | fail "pubkey fault"
  return (τ.charged 100).put 0 (.k 0)

/-- Where the tape finds the clock (`FX_SLOT_CLOCK`). -/
def clockAt : Nat := 127 * 2 ^ 24

/-- `sol_get_clock_sysvar` to the stack or the heap. -/
def sysClock (F : FEnv) (τ : XSt) : TM XSt := do
  let (out, τ) ← pin F τ 1
  ensure (out < 0x400000000) "clock destination"
  let some (r, o) := Sym.writeRegion F.cx out 40 | fail "clock destination"
  ensure ((r = .stack ∨ r = .heap) ∧ o % 8 = 0) "clock destination"
  return (← ofExcept (writeCells F (.flat r o) 0 ((List.range 40).map fun j => .src (clockAt + j)) (τ.charged 140))).put 0 (.k 0)

/-! Address derivation. The seeds are bytes the facts fix, so the address is a constant. -/

/-- `len` bytes from `p` on that the facts fix. -/
def knownBytes (F : FEnv) (τ : XSt) (p : Place) (len : Nat) : TM (List UInt8) := do
  let cs ← ofExcept (readCells F τ p 0 len)
  let ks ← concCells F (len + 1) cs
  match constBytes ks with
  | some bs => pure bs
  | none => fail "bytes not known"

/-- A slice a system call reads. -/
def knownSlice (F : FEnv) (τ : XSt) (ptr len : UInt64) : TM (List UInt8) :=
  if len = 0 then pure [] else
    match Sym.readRegion F.cx ptr len with
    | some (r, o) => knownBytes F τ (.flat r o) len.toNat
    | none => fail s!"fault at {τ.pc}: slice {ptr}"

/-- A slice of records of `sz` bytes, without what follows their first `keep` (`dropPad`): nothing has to be known of that. -/
def knownRecords (F : FEnv) (τ : XSt) (sz keep : Nat) (ptr len : UInt64) : TM (List UInt8) :=
  if len = 0 then pure [] else
    match Sym.readRegion F.cx ptr len with
    | some (r, o) => do
      let cs ← ofExcept (readCells F τ (.flat r o) 0 len.toNat)
      let ks ← concCells F (len.toNat + 1) (cs.mapIdx fun j c => if j % sz < keep then c else .k 0)
      match constBytes ks with
      | some bs => pure bs
      | none => fail "bytes not known"
    | none => fail s!"fault at {τ.pc}: slice {ptr}"

/-- The `n` descriptors at `sp`. -/
def knownDescs (F : FEnv) (τ : XSt) (sp n : UInt64) : TM (List UInt8) :=
  if n * 16 = 0 then pure [] else do
    let (r, o) ← ofExcept (Sym.descArray F.cx sp n)
    knownBytes F τ (.flat r o) (n * 16).toNat

/-- The seeds `D` describes from the `idx`-th on, after `acc` (`pdaSeedBytes`). -/
def knownSeeds (F : FEnv) (τ : XSt) (D : ByteArray) : Nat → Nat → ByteArray → TM ByteArray
  | 0, _, acc => pure acc
  | k + 1, idx, acc => do
    let len := Sbpf.readU64LE D (idx * 16 + 8)
    ensure (len ≤ 32) "long seed"
    let b ← knownSlice F τ (Sbpf.readU64LE D (idx * 16)) len
    knownSeeds F τ D k (idx + 1) (acc ++ ⟨b.toArray⟩)

/-! Seeds that differ from run to run: the tape derives the address (`CallSpec.derive`), and the program's derivation is
the one of the tape whose words are the same expressions. -/

/-- A slice as it lies there. -/
def sliceCells (F : FEnv) (τ : XSt) (ptr len : UInt64) : TM (List Cell) :=
  if len = 0 then pure [] else
    match Sym.readRegion F.cx ptr len with
    | some (r, o) => ofExcept (readCells F τ (.flat r o) 0 len.toNat)
    | none => fail s!"fault at {τ.pc}: slice {ptr}"

/-- The seeds `D` describes from the `idx`-th on. -/
def seedCells (F : FEnv) (τ : XSt) (D : ByteArray) : Nat → Nat → TM (List Cell)
  | 0, _ => pure []
  | k + 1, idx => do
    let len := Sbpf.readU64LE D (idx * 16 + 8)
    ensure (len ≤ 32) "long seed"
    let b ← sliceCells F τ (Sbpf.readU64LE D (idx * 16)) len
    let l ← seedCells F τ D k (idx + 1)
    return b ++ l

/-- Cells as words of eight. -/
def wordsOf (F : FEnv) : Nat → List Cell → TM (List Atom)
  | 0, _ => fail "wordsOf"
  | _ + 1, [] => pure []
  | n + 1, c :: cs => do
    let x ← word F ((c :: cs).take 8)
    let l ← wordsOf F n ((c :: cs).drop 8)
    return x :: l

/-- Where the tape derives an address from these words. -/
def findDerive (X : XEnv) (find : Bool) (n : Nat) (ws : List Atom) : Option Nat :=
  (List.range X.calls.size).find? fun j => decide (X.calls[j]!.spec.derive = some (find, n) ∧ X.calls[j]!.ins.toList = ws)

/-- The tape's derivation for the `n` seeds that `D` describes and the program `pid`, if it has one. -/
def derived (F : FEnv) (τ : XSt) (find : Bool) (D : ByteArray) (n : Nat) (pid : List Cell) : TM (Option Nat) :=
  if F.X.calls.any (·.spec.derive.isSome) then do
    let sd ← seedCells F τ D n 0
    let ws ← wordsOf F (sd.length + 33) (sd ++ pid)
    return findDerive F.X find sd.length ws
  else pure none

/-- The bytes of `n` of the tape's values, from number `i` on. -/
def rawCells (F : FEnv) : Nat → Nat → TM (List Cell)
  | 0, _ => pure []
  | n + 1, i => do
    let x ← node (.raw i)
    let t ← table
    let l ← rawCells F n (i + 1)
    return (List.range 8).map (storeCell F t x) ++ l

/-- An address and its bump go to `out` and `bp`. `more`: units that are values. -/
def putFound (F : FEnv) (τ : XSt) (out bp : UInt64) (cost : Nat) (more : List Atom) (addr : List Cell) (bump : Cell) : TM XSt := do
  let some (r, o) := Sym.writeRegion F.cx out 32 | fail "address destination"
  let some (r', o') := Sym.writeRegion F.cx bp 1 | fail "bump destination"
  ensure (o' + 1 ≤ o ∨ o + 32 ≤ o') "address and bump overlap"
  let τ ← ofExcept (writeCells F (.flat r o) 0 addr (τ.charged cost))
  let τ ← ofExcept (writeCells F (.flat r' o') 0 [bump] τ)
  return { τ.put 0 (.k 0) with calls := more ++ τ.calls }

def findAt (F : FEnv) (τ : XSt) (sp n pp out bp : UInt64) : TM XSt := do
  ensure (n ≤ 15) "too many seeds"
  let D ← knownDescs F τ sp n
  let p ← sliceCells F τ pp 32
  let o ← derived F τ true ⟨D.toArray⟩ n.toNat p
  match o with
  | some j => do
    let at' := F.X.calls[j]!.at'
    let addr ← rawCells F 4 (at' + 1)
    let b ← rawCells F 1 at'
    let u ← node (.raw (at' + 5))
    putFound F τ out bp 0 [u] addr (b.getD 0 .unk)
  | none => do
  let sd ← knownSeeds F τ ⟨D.toArray⟩ n.toNat 0 ByteArray.empty
  let pid ← knownSlice F τ pp 32
  let some (k, h) := findAddress sd ⟨pid.toArray⟩ | fail "no address"
  ensure (h.size = 32) "no address"
  putFound F τ out bp (pdaUnits.toNat * (k + 1)) [] ((List.range 32).map fun j => .k (h.get! j)) (.k (255 - k).toUInt8)

/-- `sol_try_find_program_address` that finds one. -/
def sysFind (F : FEnv) (τ : XSt) : TM XSt := do
  let a ← pin F τ 1
  let b ← pin F a.2 2
  let c ← pin F b.2 3
  let d ← pin F c.2 4
  let e ← pin F d.2 5
  findAt F e.2 a.1 b.1 c.1 d.1 e.1

/-- A hash that is a point of the curve, and so no address. -/
def onCurve32 (h : ByteArray) : Bool := h.size = 32 && ed25519OnCurve h

/-- An address goes to `out`. -/
def putCreated (F : FEnv) (τ : XSt) (out : UInt64) (addr : List Cell) : TM XSt := do
  let some (r, o) := Sym.writeRegion F.cx out 32 | fail "address destination"
  let τ ← ofExcept (writeCells F (.flat r o) 0 addr (τ.charged pdaUnits.toNat))
  return τ.put 0 (.k 0)

/-- The derived address `h` goes to `out`, if it is one. -/
def createTo (F : FEnv) (τ : XSt) (h : ByteArray) (out : UInt64) : TM XSt :=
  if onCurve32 h = true then pure ((τ.charged pdaUnits.toNat).put 0 (.k 1)) else do
  ensure (h.size = 32 ∧ ed25519OnCurve h = false) "no address"
  putCreated F τ out ((List.range 32).map fun j => .k (h.get! j))

def createAt (F : FEnv) (τ : XSt) (sp n pp out : UInt64) : TM XSt := do
  ensure (n ≤ 16) "too many seeds"
  let D ← knownDescs F τ sp n
  let p ← sliceCells F τ pp 32
  let o ← derived F τ false ⟨D.toArray⟩ n.toNat p
  match o with
  | some j => do
    let addr ← rawCells F 4 (F.X.calls[j]!.at' + 1)
    putCreated F τ out addr
  | none => do
  let sd ← knownSeeds F τ ⟨D.toArray⟩ n.toNat 0 ByteArray.empty
  let pid ← knownSlice F τ pp 32
  createTo F τ (addressHash sd ⟨pid.toArray⟩) out

/-- `sol_create_program_address`: the address, or 1 where the hash is a point of the curve. -/
def sysCreate (F : FEnv) (τ : XSt) : TM XSt := do
  let a ← pin F τ 1
  let b ← pin F a.2 2
  let c ← pin F b.2 3
  let d ← pin F c.2 4
  createAt F d.2 a.1 b.1 c.1 d.1

/-- The lengths of the slices that `D` describes from the `idx`-th on, after `acc`. All of them can be read. -/
def logLens (F : FEnv) (D : ByteArray) : Nat → Nat → Nat → TM Nat
  | 0, _, acc => pure acc
  | k + 1, idx, acc => do
    let len := Sbpf.readU64LE D (idx * 16 + 8)
    ensure (len = 0 ∨ (Sym.readRegion F.cx (Sbpf.readU64LE D (idx * 16)) len).isSome = true) "log fault"
    logLens F D k (idx + 1) (acc + len.toNat)

/-- `sol_log_data`: nothing of it can be seen but its cost, whatever the bytes are. -/
def sysLogData (F : FEnv) (τ : XSt) : TM XSt := do
  let a ← pin F τ 1
  let b ← pin F a.2 2
  ensure (b.1 ≤ 64) "too many log slices"
  let D ← knownDescs F b.2 a.1 b.1
  let n ← logLens F ⟨D.toArray⟩ b.1.toNat 0 0
  ensure (n < 2 ^ 40) "log slices"
  return (b.2.charged (100 + (100 * b.1.toNat + n))).put 0 (.k 0)

/-- The slices fed to the hash one after the other, as the runtime does it. -/
def shaFeed : List ByteArray → Sha256State → Sha256State
  | [], sha => sha
  | b :: bs, sha => shaFeed bs (if b.size = 0 then sha else sha256UpdateSlice sha b 0 b.size)

def shaDigest (bs : List ByteArray) : ByteArray := sha256Final (shaFeed bs sha256Init)

/-- What hashing the slices costs, beside the call. -/
def shaUnits : List ByteArray → Nat
  | [] => 0
  | b :: bs => max 10 (b.size / 2) + shaUnits bs

/-- The slices that `D` describes from the `idx`-th on: bytes that the facts fix. -/
def knownParts (F : FEnv) (τ : XSt) (D : ByteArray) : Nat → Nat → TM (List ByteArray)
  | 0, _ => pure []
  | k + 1, idx => do
    let len := Sbpf.readU64LE D (idx * 16 + 8)
    ensure (len ≤ 10240) "a long slice"
    let b ← knownSlice F τ (Sbpf.readU64LE D (idx * 16)) len
    let bs ← knownParts F τ D k (idx + 1)
    return ⟨b.toArray⟩ :: bs

/-- A hash of 32 bytes goes to `out`. -/
def hashTo (F : FEnv) (τ : XSt) (cost : Nat) (h : ByteArray) (out : UInt64) : TM XSt := do
  let some (r, o) := Sym.writeRegion F.cx out 32 | fail "hash destination"
  ensure (h.size = 32) "hash"
  let τ ← ofExcept (writeCells F (.flat r o) 0 ((List.range 32).map fun j => .k (h.get! j)) (τ.charged cost))
  return τ.put 0 (.k 0)

/-- `sol_sha256` of bytes that the facts fix. -/
def sysSha (F : FEnv) (τ : XSt) : TM XSt := do
  let a ← pin F τ 1
  let b ← pin F a.2 2
  let c ← pin F b.2 3
  ensure (b.1 ≤ 64) "too many slices"
  let D ← knownDescs F c.2 a.1 b.1
  let bs ← knownParts F c.2 ⟨D.toArray⟩ b.1.toNat 0
  hashTo F c.2 (85 + shaUnits bs) (shaDigest bs) c.1

/-! Sysvars and return data. -/

/-- Bytes of a sysvar: the clock is the tape's, the rent the shape's. -/
def sysvarCells (F : FEnv) (id : ByteArray) : Option (List Cell) :=
  if id = SYSVAR_CLOCK_ID then some ((List.range 40).map fun j => .src (clockAt + j))
  else if id = SYSVAR_RENT_ID then some ((List.range F.X.T.rentVar.size).map fun j => .k (F.X.T.rentVar.get! j))
  else none

/-- `sol_get_rent_sysvar` to the stack or the heap. -/
def sysRent (F : FEnv) (τ : XSt) : TM XSt := do
  let a ← pin F τ 1
  ensure (a.1 < 0x400000000 ∧ F.X.T.rentVar.size = 17) "rent destination"
  let some (r, o) := Sym.writeRegion F.cx a.1 24 | fail "rent destination"
  ensure ((r = .stack ∨ r = .heap) ∧ o % 8 = 0) "rent destination"
  return (← ofExcept (writeCells F (.flat r o) 0 ((List.range 24).map fun j => .k ((F.X.T.rentVar ++ zeroBytes 7).get! j)) (a.2.charged 124))).put 0 (.k 0)

/-- `sol_get_sysvar` of a part that the sysvar has. -/
def sysGetSysvar (F : FEnv) (τ : XSt) : TM XSt := do
  let a ← pin F τ 1
  let b ← pin F a.2 2
  let c ← pin F b.2 3
  let d ← pin F c.2 4
  let id ← knownSlice F d.2 a.1 32
  let some cs := sysvarCells F ⟨id.toArray⟩ | fail "sysvar"
  ensure (b.1 < 0x400000000 ∧ d.1 ≠ 0 ∧ c.1.toNat + d.1.toNat ≤ cs.length ∧ cs.length ≤ 64) "sysvar"
  let some (r, o) := Sym.writeRegion F.cx b.1 d.1 | fail "sysvar destination"
  return (← ofExcept (writeCells F (.flat r o) 0 ((cs.drop c.1.toNat).take d.1.toNat) (d.2.charged (100 + memOpCuCost d.1).toNat))).put 0 (.k 0)

/-- `sol_set_return_data`. -/
def sysSetRet (F : FEnv) (τ : XSt) : TM XSt := do
  let a ← pin F τ 1
  let b ← pin F a.2 2
  ensure (b.1 ≠ 0 ∧ b.1 ≤ MAX_RETURN_DATA) "return data"
  let some (r, o) := Sym.readRegion F.cx a.1 b.1 | fail "return data fault"
  let cs ← ofExcept (readCells F b.2 (.flat r o) 0 b.1.toNat)
  return { (b.2.charged (b.1 / 250 + 100).toNat).put 0 (.k 0) with ret := some cs, retPid := F.self }

/-- `sol_get_return_data`. -/
def sysGetRet (F : FEnv) (τ : XSt) : TM XSt := do
  let a ← pin F τ 1
  let b ← pin F a.2 2
  let c ← pin F b.2 3
  let some cs := c.2.ret | fail "return data not known"
  ensure (cs.length ≤ 1024) "return data"
  let n := min cs.length b.1.toNat
  if n = 0 then return (c.2.charged 100).put 0 (.k cs.length.toUInt64)
  ensure (c.2.retPid.size = 32) "return data"
  let some (r, o) := Sym.writeRegion F.cx a.1 n.toUInt64 | fail "return data fault"
  let some (r', o') := Sym.writeRegion F.cx c.1 32 | fail "return data fault"
  let τ ← ofExcept (writeCells F (.flat r o) 0 (cs.take n) (c.2.charged (100 + (n + 32) / 250)))
  let τ ← ofExcept (writeCells F (.flat r' o') 0 ((List.range 32).map fun j => .k (c.2.retPid.get! j)) τ)
  return τ.put 0 (.k cs.length.toUInt64)

/-- The address `x + off` in a table of read-only data, when `x` is not a constant and the facts keep
it inside. -/
def tableAt (F : FEnv) (x : Atom) (off : UInt64) (len : Nat) : TM (Option Atom) := do
  let t ← table
  if x.isConst || (findWin F t x off len false).isSome || (F.X.facts.value t x).isSome then return none
  let a ← bin .add x (.k off)
  let lo ← bin .leu (.k F.cx.rodata.vaddr) a
  let hi ← bin .leu a (.k (F.cx.rodata.vaddr + (F.P.ro.size - len).toUInt64))
  let t ← table
  if F.X.facts.decide t lo = some true ∧ F.X.facts.decide t hi = some true ∧ len ≤ F.P.ro.size ∧
      F.cx.rodata.vaddr.toNat + F.P.ro.size ≤ 0x200000000 then return some a
  return none

def XSt.next (τ : XSt) (i : Insn) : XSt := { τ with pc := τ.pc + i.slots, used := τ.used + 1 }

def ldx (F : FEnv) (τ : XSt) (w : MemWidth) (d s : Reg) (off : Int16) : TM XSt := do
  let τ1 := { τ with pc := τ.pc + 1, used := τ.used + 1 }
  let x ← τ.reg s
  match ← tableAt F x (offU off) w.bytes.toNat with
  | some a => return τ1.put d (← node (.ro F.pi w a))
  | none =>
    let (p, y, _) ← place F τ x (offU off) w.bytes.toNat false (Sym.loadRegion F.cx · w.bytes)
    let cs ← ofExcept (readCells F τ p 0 w.bytes.toNat)
    if .unk ∈ cs then return { τ1.put s y with regs := (τ1.put s y).regs.set! d.toNat none }
    return (τ1.put s y).put d (← word F cs)

/-- A store of `v`; of a register that was never set, bytes that are not known. -/
def store (F : FEnv) (τ : XSt) (w : MemWidth) (d : Reg) (off : Int16) (v : Option Atom) : TM XSt := do
  let (p, y, _) ← place F τ (← τ.reg d) (offU off) w.bytes.toNat true (Sym.storeRegion F.cx · w.bytes)
  let t ← table
  ofExcept (writeCells F p 0 ((List.range w.bytes.toNat).map (fun i => (v.map fun v => storeCell F t v i).getD .unk))
    ({ τ with pc := τ.pc + 1, used := τ.used + 1 }.put d y))

/-- A call that is followed into the callee. -/
def enter (τ : XSt) (r10 : Atom) (tgt : Nat) : XSt :=
  let g (r : Nat) := τ.regs.getD r none
  { τ.put 10 r10 with
    used := τ.used + 1, frames := τ.frames.push ⟨g 6, g 7, g 8, g 9, g 10, τ.pc + 1⟩, pc := tgt }

/-- `sol_get_stack_height`. -/
def sysHeight (F : FEnv) (τ : XSt) : XSt := (τ.charged 100).put 0 (.k F.height.toUInt64)

def sysCall (F : FEnv) (τ : XSt) (h : UInt32) : TM XSt :=
  if h = SYS_SOL_MEMCPY then sysCopy F true τ
  else if h = SYS_SOL_MEMMOVE then sysCopy F false τ
  else if h = SYS_SOL_MEMSET then sysSet F τ
  else if h = SYS_SOL_MEMCMP then sysCmp F τ
  else if h = SYS_SOL_LOG then sysLog F τ
  else if h = SYS_SOL_LOG_PUBKEY then sysLogPubkey F τ
  else if h = SYS_SOL_GET_CLOCK_SYSVAR then sysClock F τ
  else if h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then sysFind F τ
  else if h = SYS_SOL_CREATE_PROGRAM_ADDRESS then sysCreate F τ
  else if h = SYS_SOL_GET_RENT_SYSVAR then sysRent F τ
  else if h = SYS_SOL_GET_SYSVAR then sysGetSysvar F τ
  else if h = SYS_SOL_SET_RETURN_DATA then sysSetRet F τ
  else if h = SYS_SOL_GET_RETURN_DATA then sysGetRet F τ
  else if h = SYS_SOL_LOG_DATA then sysLogData F τ
  else if h = SYS_SOL_SHA256 then sysSha F τ
  else if h = SYS_SOL_GET_STACK_HEIGHT then pure (sysHeight F τ)
  else fail s!"system call {h} at {τ.pc}"

def callee (F : FEnv) (τ : XSt) (r10 : Atom) (tgt : Nat) : TM (Option Nat) :=
  match r10 with
  | .k v => findCall F τ tgt v (τ.regs.toList.drop 1 |>.take 5) F.X.calls.size
  | .v _ => pure none

def step (F : FEnv) (τ : XSt) : TM Next := do
  ensure (τ.pc < F.P.p.numSlots) "end of the program"
  let some i := F.P.p.insns[τ.pc]! | fail "second slot"
  match i with
  | .alu64Imm .. | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. => return .go (← aluStep F i (τ.next i))
  | .endian k d => return .go ((τ.next i).put d (← endian k (← τ.reg d)))
  | .lddw d v => return .go ((τ.next i).put d (.k v))
  | .ldx w d s off => return .go (← ldx F τ w d s off)
  | .stx w d s off => return .go (← store F τ w d off (τ.regs.getD s.toNat none))
  | .stImm w d off imm => return .go (← store F τ w d off (some (.k (sext32To64 imm))))
  | .ja off => return .go { τ with pc := jumpTargetPc τ.pc off, used := τ.used + 1 }
  | .jcc64Imm c d off imm => do branch F τ false c (← τ.reg d) (.k (sext32To64 imm)) off
  | .jcc64Reg c d s off => do branch F τ false c (← τ.reg d) (← τ.reg s) off
  | .jcc32Imm c d off imm => do branch F τ true c (← τ.reg d) (.k (sext32To64 imm)) off
  | .jcc32Reg c d s off => do branch F τ true c (← τ.reg d) (← τ.reg s) off
  | .callImm tgt => do
    ensure (tgt < F.P.p.numSlots ∧ F.P.p.insns[tgt]!.isNone = false) "call target"
    ensure (τ.frames.size + 1 < F.P.p.cfg.maxCallDepth) "call depth"
    let r10 ← bin .add (← τ.reg 10) (.k (callFrameBump F.P.p.version F.P.p.cfg))
    match ← callee F τ r10 tgt with
    | some j => return .go (← applyCall F τ j)
    | none => return .go (enter τ r10 tgt)
  | .callReg r => do
    ensure (τ.frames.size + 1 < F.P.p.cfg.maxCallDepth) "call depth"
    let (v, τ) ← pin F τ r
    ensure (F.P.p.cfg.textVaddr ≤ v ∧ (v - F.P.p.cfg.textVaddr).toNat / 8 < F.P.p.numSlots) "call target"
    let r10 ← bin .add (← τ.reg 10) (.k (callFrameBump F.P.p.version F.P.p.cfg))
    return .go (enter τ r10 ((v - F.P.p.cfg.textVaddr).toNat / 8))
  | .callSyscall h =>
    if h = INVOKE_RUST ∨ h = INVOKE_C then F.cpi τ (h = INVOKE_RUST) else return .go (← sysCall F τ h)
  | .exit =>
    if τ.frames.size > 0 then
      let f := τ.frames.back!
      return .go { τ with used := τ.used + 1, regs := retRegs τ.regs f.r6 f.r7 f.r8 f.r9 f.r10, frames := τ.frames.pop, pc := f.ret }
    else return .done { τ with used := τ.used + 1 }

/-- To the program's exit. -/
def run (F : FEnv) : Nat → XSt → TM XSt
  | 0, _ => fail "step limit"
  | n + 1, τ => do
    match ← step F τ with
    | .done τ => return τ
    | .go τ => run F n τ

theorem TM.run_bind {α β : Type} (x : TM α) (f : α → TM β) (t : Tab) :
    (x >>= f).run t = match x.run t with | .ok (a, t') => (f a).run t' | .error e => .error e := rfl

/-- `run` as a loop: a path has up to a million instructions, and a tile of a validator 8 MB of stack. -/
def runLoop (F : FEnv) : Nat → XSt → Tab → Except String (XSt × Tab)
  | 0, _, _ => .error "step limit"
  | n + 1, τ, t =>
    match (step F τ).run t with
    | .error e => .error e
    | .ok (.done τ, t) => .ok (τ, t)
    | .ok (.go τ, t) => runLoop F n τ t

theorem runLoop_eq (F : FEnv) : ∀ (n : Nat) (τ : XSt) (t : Tab), runLoop F n τ t = (run F n τ).run t
  | 0, _, _ => rfl
  | n + 1, τ, t => by
    unfold runLoop run
    rw [TM.run_bind]
    cases (step F τ).run t with
    | error e => rfl
    | ok r =>
      obtain ⟨a, t'⟩ := r
      cases a with
      | done τ => rfl
      | go τ => exact runLoop_eq F n τ t'

def runTM (F : FEnv) (n : Nat) (τ : XSt) : TM XSt := ⟨runLoop F n τ, fun h => (run F n τ).mono (by rw [← runLoop_eq]; exact h)⟩

@[csimp] theorem run_eq_loop : @run = @runTM := by
  funext F n τ
  cases h : run F n τ with
  | mk r m =>
    have : r = runLoop F n τ := by funext t; rw [runLoop_eq, h]
    subst this
    rfl

/-! ## The instruction it runs in -/

/-- Spans in order and apart, in the input and among the accounts, inside the image. -/
def Frame.Ok (f : Frame) : Prop :=
  (∀ s ∈ f.spans.toList, s.off + s.len ≤ f.base.size) ∧
    f.spans.toList.Pairwise (fun s r => s.off + s.len ≤ r.off ∧ (s.at' + s.len ≤ r.at' ∨ r.at' + r.len ≤ s.at')) ∧
    f.regs.size = 11 ∧ f.base.size < 2 ^ 32 ∧ f.stack < 2 ^ 32 ∧ f.heap < 2 ^ 32

instance (f : Frame) : Decidable f.Ok := by unfold Frame.Ok; infer_instance

/-- A window keeps to one span of the input wherever it goes. -/
def Frame.WinOk (f : Frame) (W : Win) : Prop :=
  ∀ s ∈ f.spans.toList, W.zhi ≤ s.at' ∨ s.at' + s.len ≤ W.zlo ∨ (s.at' ≤ W.zlo ∧ W.zhi ≤ s.at' + s.len)

instance (f : Frame) (W : Win) : Decidable (f.WinOk W) := by unfold Frame.WinOk; infer_instance

def ctxOf (P : Prog) (f : Frame) : Sym.Ctx :=
  { ver := P.p.version, cfg := P.p.cfg, code := []
    stack := ⟨0x200000000, f.stack⟩, heap := ⟨0x300000000, f.heap⟩, input := ⟨0x400000000, f.base.size⟩
    rodata := ⟨if P.p.version = .v3 then 0 else P.roVaddr, P.ro.size⟩, known := [], ro := [] }

end Trjitt.Decompile.FissionCert
