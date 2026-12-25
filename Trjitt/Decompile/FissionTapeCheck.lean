import Trjitt.Decompile.FissionTapeInner

/-!
# The check of a kept path

`certifyFissionTape` checks a tape of the recorder (`sim/pool_fission.c`) against the programs it
was recorded from, on a transaction of a given shape (`Cert`). What it accepts is proved of the programs
in `FissionTapeSound.lean`. The certificate comes from the recorder and is not trusted: windows,
their extents and the compute-unit limit are hints that the check bears out or refuses.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape)

/-! ## The certificate -/

/-- A window as the recorder saw it (`FxCertWin`). -/
structure WinHint where
  root : UInt64
  lo : UInt64
  span : UInt64
  first : Nat
  last : Nat
  wrote : Bool
  /-- Which of the RANGEs that match it is. -/
  nth : Nat
  deriving Repr, Inhabited

structure Cert where
  tape : FissionTape
  shape : Shape
  wins : Array WinHint
  /-- The transaction's compute-unit limit. -/
  limit : Nat
  /-- The last instruction's result. -/
  code : UInt64
  deriving Inhabited

/-! ## The tape's form -/

/-- The values an operation reads. -/
def FissionOp.refs : FissionOp → List Nat
  | .bin _ a b | .storex _ a b _ => [a, b]
  | .range a b c => [a, b, c]
  | .un _ a | .acca a | .accb a | .guard a _ | .store _ a _ | .out a _ | .roload _ a _ | .loadx _ _ a => [a]
  | .nop | .load .. | .call _ | .callout .. | .accz | .acceq => []

/-- Operation `i` reads values defined before it, and a call is followed by its results. -/
def opOk (t : FissionTape) (i : Nat) : Bool :=
  (t.ops[i]!.refs.all fun a => a < t.consts.size + i) &&
    match t.ops[i]! with
    | .call j =>
      match t.calls[j]? with
      | none => false
      | some c => (c.derive.isNone || (c.outs.size == 4 && c.rets.isEmpty)) && c.regs.toList.all (fun a => a < t.consts.size + i) && c.ins.toList.all (fun q => q.2.2 < t.consts.size + i) &&
          (List.range (c.nres + 1)).all fun k => t.ops[i + 1 + k]? = some (.callout k j)
    | _ => true

def tapeOk (t : FissionTape) : Bool := (List.range t.ops.size).all (opOk t)

def Node.refs : Node → List Atom
  | .raw _ | .load .. => []
  | .loadx _ _ a | .un _ a | .ro _ _ a => [a]
  | .bin _ a b => [a, b]

/-- Every node is made of earlier ones. -/
def Tab.wf (t : Tab) : Bool :=
  (List.range t.nodes.size).all fun i => t.nodes[i]!.refs.all fun a => match a with
    | .k _ => true
    | .v n => n < i

/-! ## The tape's values in the table -/

/-- `x` for the operand `a`. -/
def opnd (vals : Array Atom) (a : Nat) : Atom := vals.getD a (.k 0)

/-- Value `b` is what a RANGE lets be nothing but 0: a window that stays where it was recorded. -/
def pinnedAt (t : FissionTape) (b : Nat) : Bool :=
  t.consts.size ≤ b && match t.ops[b - t.consts.size]! with
    | .range _ lo span => lo < t.consts.size && span < t.consts.size && t.consts.getD lo 1 == 0 && t.consts.getD span 1 == 0
    | _ => false

/-- The table's value for operation `i`. What the checker has no use for stays what the tape says
it is (`Node.raw`). -/
def canonOp (t : FissionTape) (vals : Array Atom) (i : Nat) : FissionOp → TM Atom
  | .load w a => node (.load w a)
  | .bin op a b => bin op (opnd vals a) (opnd vals b)
  | .un op a => mkUn op (opnd vals a)
  | .roload w a p => node (.ro (t.ros.getD p 0) w (opnd vals a))
  | .range a _ _ => pure (opnd vals a)
  | .loadx w a b => if pinnedAt t b then node (.load w a) else node (.loadx w a (opnd vals b))
  | .call _ | .callout .. | .acceq => node (.raw i)
  | .nop | .accz | .acca _ | .accb _ | .guard .. | .store .. | .out .. | .storex .. => pure (.k 0)

def canon (t : FissionTape) : List FissionOp → Array Atom → TM (Array Atom)
  | [], vals => pure vals
  | o :: l, vals => do canon t l (vals.push (← canonOp t vals vals.size o))

/-- `canon` as a loop (`runLoop`). -/
def canonLoop (t : FissionTape) : List FissionOp → Array Atom → Tab → Except String (Array Atom × Tab)
  | [], vals, tab => .ok (vals, tab)
  | o :: l, vals, tab =>
    match (canonOp t vals vals.size o).run tab with
    | .error e => .error e
    | .ok (x, tab) => canonLoop t l (vals.push x) tab

theorem canonLoop_eq (t : FissionTape) : ∀ (l : List FissionOp) (vals : Array Atom) (tab : Tab), canonLoop t l vals tab = (canon t l vals).run tab
  | [], _, _ => rfl
  | o :: l, vals, tab => by
    unfold canonLoop canon
    rw [TM.run_bind]
    cases (canonOp t vals vals.size o).run tab with
    | error e => rfl
    | ok r => exact canonLoop_eq t l _ _

def canonTM (t : FissionTape) (l : List FissionOp) (vals : Array Atom) : TM (Array Atom) :=
  ⟨canonLoop t l vals, fun h => (canon t l vals).mono (by rw [← canonLoop_eq]; exact h)⟩

@[csimp] theorem canon_eq_loop : @canon = @canonTM := by
  funext t l vals
  cases h : canon t l vals with
  | mk r m =>
    have : r = canonLoop t l vals := by funext tab; rw [canonLoop_eq, h]
    subst this
    rfl

/-- What the guards say. -/
def factsOf (t : Tab) (vals : Array Atom) : List FissionOp → Facts → Facts
  | [], f => f
  | .guard a pol :: l, f => factsOf t vals l (f.learn t (opnd vals a) pol)
  | _ :: l, f => factsOf t vals l f

/-- The tape's calls, their operands in the table. -/
def callsOf (t : FissionTape) (vals : Array Atom) : List CanonCall :=
  (List.range t.ops.size).filterMap fun i =>
    match t.ops[i]! with
    | .call j =>
      let c := t.calls.getD j default
      some { spec := c, at' := t.consts.size + i, regs := c.regs.map (opnd vals), ins := c.ins.map fun q => opnd vals q.2.2 }
    | _ => none

/-- The window a hint describes, on a value `d` that a RANGE bounds as the hint says. -/
def winAt (tab : Tab) (h : WinHint) (d : Atom) : Option Win :=
  let root := match tab.get d with
    | some (.bin .sub r (.k r0)) => if r0 = h.root then some r else none
    | _ => none
  let l := h.lo.toInt64.toInt
  let zlo := (h.first : Int) + l
  let zhi := (h.last : Int) + l + h.span.toNat
  match (if h.root = 0 then some d else root) with
  | none => none
  | some r =>
    if h.first < h.last ∧ 0 ≤ zlo ∧ slotOf zlo.toNat = slotOf h.first ∧ slotOf zhi.toNat = slotOf h.first ∧
        l ≤ 0 ∧ 0 ≤ l + h.span.toNat then
      some { root := r, r0 := h.root, d := d, lo := h.first, hi := h.last,
             zlo := zlo.toNat, zhi := zhi.toNat, wrote := h.wrote, rep := 0 }
    else none

/-- What the tape's RANGEs with the hint's bounds bound. -/
def rangesOf (vals : Array Atom) (h : WinHint) (ops : List FissionOp) : List Atom :=
  ops.filterMap fun o =>
    match o with
    | .range a b c => if opnd vals b = .k h.lo ∧ opnd vals c = .k h.span then some (opnd vals a) else none
    | _ => none

def winOf (ops : List FissionOp) (tab : Tab) (vals : Array Atom) (h : WinHint) : Option Win :=
  match (rangesOf vals h ops).eraseDups.filterMap (winAt tab h) with
  | [] => none
  | W :: l => some ((W :: l).getD h.nth (l.getLastD W))

/-- The windows move together: the difference of what they move with is what it was. -/
def tied (F : Facts) (p q : Win) : TM Bool := do
  if p.d = q.d then return true
  if slotOf p.lo ≠ slotOf q.lo then return false
  let a ← bin .eq (← bin .sub p.root q.root) (.k (p.r0 - q.r0))
  if F.decide (← table) a = some true then return true
  let b ← bin .eq (← bin .sub q.root p.root) (.k (q.r0 - p.r0))
  return F.decide (← table) b = some true

/-- One representative for every set of windows that move together. `reps` has those of `ws` so far. -/
def repsOf (F : Facts) (ws : Array Win) : List (Nat × Nat) → List Nat → TM (List Nat)
  | [], reps => pure reps
  | (i, j) :: l, reps => do
    let ri := reps.getD i 0
    let rj := reps.getD j 0
    if ri = rj then repsOf F ws l reps
    else if ← tied F ws[i]! ws[j]! then repsOf F ws l (reps.map fun r => if r = ri then rj else r)
    else repsOf F ws l reps

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range i).map fun j => (i, j)

def withReps (ws : Array Win) (reps : List Nat) : Array Win :=
  (Array.range ws.size).map fun i => { ws[i]! with rep := reps.getD i i }

/-- Two windows never meet: they are in different accounts, or their reaches are apart, or a guard
says so. -/
def apart (F : Facts) (p q : Win) : TM Bool := do
  if slotOf p.lo ≠ slotOf q.lo ∨ p.zhi ≤ q.zlo ∨ q.zhi ≤ p.zlo then return true
  let lp := (p.hi - p.lo).toUInt64
  let lq := (q.hi - q.lo).toUInt64
  let k := (q.lo.toUInt64 - q.r0) - (p.lo.toUInt64 - p.r0) - lp
  let d ← bin .add (← bin .sub q.root p.root) (.k k)
  let c ← bin .leu d (.k (0 - lp - lq))
  return F.decide (← table) c = some true

/-- Every pair of windows that needs it is apart. -/
def allApart (F : Facts) (ws : Array Win) : List (Nat × Nat) → TM Unit
  | [] => pure ()
  | (i, j) :: l =>
    if (ws[i]!.wrote ∨ ws[j]!.wrote) ∧ ws[i]!.rep ≠ ws[j]!.rep then do
      let b ← apart F ws[j]! ws[i]!
      ensure (b = true) (s!"windows {j} and {i} may meet")
      allApart F ws l
    else allApart F ws l

/-! ## Compute units -/

/-- A sum: a constant and multiples of values, modulo `2^64`. -/
structure Lin where
  c : UInt64 := 0
  t : List (Nat × UInt64) := []

def Lin.addTerm (n : Nat) (k : UInt64) : List (Nat × UInt64) → List (Nat × UInt64)
  | [] => [(n, k)]
  | (m, j) :: l => if m = n then (m, j + k) :: l else (m, j) :: Lin.addTerm n k l

def Lin.isZero (l : Lin) : Bool := l.c = 0 ∧ l.t.all fun q => q.2 = 0

/-- `l + k * x`. -/
def Lin.add (tab : Tab) : Nat → Lin → UInt64 → Atom → Lin
  | _, l, k, .k v => { l with c := l.c + k * v }
  | 0, l, k, .v n => { l with t := Lin.addTerm n k l.t }
  | d + 1, l, k, .v n =>
    match tab.nodes[n]? with
    | some (.bin .add a b) => Lin.add tab d (Lin.add tab d l k a) k b
    | some (.bin .sub a b) => Lin.add tab d (Lin.add tab d l k a) (0 - k) b
    | some (.bin .mul a (.k c)) => Lin.add tab d l (k * c) a
    | _ => { l with t := Lin.addTerm n k l.t }

/-- What a call of the tape takes at most: a re-run, or the search for a bump. -/
def callLimit : Nat := 400000

/-- No less than what `τ` has charged, when a call takes at most `callLimit`. -/
def chargeBound (τ : XSt) : Nat := τ.used + (τ.hops.map (·.2)).sum + τ.calls.length * callLimit

/-- What `τ` has charged. -/
def chargeLin (tab : Tab) (τ : XSt) : Option Lin :=
  if τ.hops.all fun h => isBool tab 4 h.1 then
    let l : Lin := { c := τ.used.toUInt64 }
    let l := τ.hops.foldl (fun l h => Lin.add tab 64 { l with c := l.c + h.2.toUInt64 } (0 - h.2.toUInt64) h.1) l
    some (τ.calls.foldl (fun l x => Lin.add tab 64 l 1 x) l)
  else none

/-- The value is the number of instructions a re-run took. -/
def isSteps (t : FissionTape) (tab : Tab) (x : Atom) : Bool :=
  match tab.get x with
  | some (.raw i) => t.consts.size ≤ i && i < t.consts.size + t.ops.size &&
      match t.ops[i - t.consts.size]! with
      | .callout k j => (t.calls.getD j default).nres ≤ k
      | _ => false
  | _ => false

/-- The tape's units `u`, within the limit, are those the programs charged, and the `limit - start`
that were charged before the first of them. -/
def unitsOk (tp : FissionTape) (tab : Tab) (guards : List Atom) (τ : XSt) (u : Atom) (limit start : Nat) : Bool :=
  match chargeLin tab τ with
  | none => false
  | some l =>
    let l := Lin.add tab 4096 { l with c := l.c + (limit - start).toUInt64 } (0 - 1) u
    l.isZero && τ.calls.all (isSteps tp tab) && start ≤ limit && limit < 2 ^ 40 && chargeBound τ < 2 ^ 60 &&
      match u with
      | .k v => v.toNat ≤ limit
      | .v _ => guards.any fun g =>
          match tab.get g with
          | some (.bin .leu x (.k c)) => x = u ∧ c.toNat ≤ limit
          | _ => false

/-! ## The stores -/

structure StoreAt where
  /-- The window it goes through. -/
  win : Option Nat
  a : Nat
  w : MemWidth
  x : Atom

def storesOf (X : XEnv) (vals : Array Atom) : List FissionOp → Except String (List StoreAt)
  | [] => .ok []
  | .store w a at' :: l => do return ⟨none, at', w, opnd vals a⟩ :: (← storesOf X vals l)
  | .storex w a b at' :: l => do
    let d := opnd vals b
    match (List.range X.wins.size).find? fun w' =>
        X.wins[w']!.d = d ∧ X.wins[w']!.lo ≤ at' ∧ at' + w.bytes.toNat ≤ X.wins[w']!.hi ∧ (X.wins[w']!.wrote = true ∨ X.wins[w']!.fixedAt = true) with
    | some w' => return ⟨if X.wins[w']!.fixedAt then none else some w', at', w, opnd vals a⟩ :: (← storesOf X vals l)
    | none => .error "a store through no window"
  | _ :: l => storesOf X vals l

/-- Byte `i` of where a store goes, as the programs left it. -/
def cellOf (X : XEnv) (τ : XSt) (s : StoreAt) (i : Nat) : Cell :=
  match s.win with
  | none => (τ.fixed[s.a + i]?).getD (X.org (s.a + i))
  | some w => match τ.moved[s.a + i]? with
    | some (v, c) => if v = X.wins[w]!.rep then c else .unk
    | none => .srcx (s.a + i) X.wins[w]!.rep

/-- A store leaves what the programs left there. -/
def storeOk (X : XEnv) (τ : XSt) (s : StoreAt) : TM Bool := do
  let cs := (List.range s.w.bytes.toNat).map (cellOf X τ s)
  if .unk ∈ cs ∨ (s.win = none ∧ ¬ (List.range s.w.bytes.toNat).all (fun i => clearOf X false (s.a + i)) = true) then return false
  -- the same bytes, though the words may be put together differently
  let t ← table
  let ds := (List.range s.w.bytes.toNat).map (wholeByte (noFrame X) t 12 s.x)
  if cs.map (wholeCell (noFrame X) t) = ds ∧ .unk ∉ ds then return true
  let x ← word (noFrame X) cs
  return x = s.x

/-- Accounts that have no lamports, neither before the transaction nor after it: there is no such
account, and nothing is said of its data. -/
def deadOf (X : XEnv) (τ : XSt) : List Nat → TM (List Nat)
  | [] => pure []
  | t :: ts => do
    let l ← deadOf X τ ts
    if (List.range 8).all fun i => τ.fixed[t * 2 ^ 24 + i]? = some (.k 0) then
      let x ← node (.load .b8 (t * 2 ^ 24))
      let tb ← table
      return if X.facts.value tb x = some 0 then t :: l else l
    else return l

/-- What the programs left at a fixed place is as it was (`t`: however it got there), or a store leaves it, or it is of no
account. -/
def leftOk (X : XEnv) (t : Tab) (dead : List Nat) (cov : Std.HashMap (Nat × Bool) Unit) (a : Nat) (c : Cell) : Bool :=
  let s := a / 2 ^ 24
  wholeCell (noFrame X) t c = X.org a || (if s = 192 then dead.contains (a % 2 ^ 24 / 40) else cov.contains (a, false) || dead.contains s)

/-- Every byte the programs wrote is one a store leaves, or is as it was. -/
def allStored (X : XEnv) (t : Tab) (dead : List Nat) (ss : List StoreAt) (τ : XSt) : Bool :=
  let cov : Std.HashMap (Nat × Bool) Unit := ss.foldl (init := {}) fun m s =>
    (List.range s.w.bytes.toNat).foldl (fun m i => m.insert (s.a + i, s.win.isSome) ()) m
  τ.fixed.all (leftOk X t dead cov) &&
    τ.moved.all (fun a vc => wholeCell (noFrame X) t vc.2 = .srcx a vc.1 ∨ cov.contains (a, true)) &&
    ss.all fun s => match s.win with
      | some w => X.wins[w]!.wrote
      | none => true

/-! ## The check -/

/-- Instructions one program of a transaction may take. -/
def stepLimit : Nat := 1400000

/-- The data of instruction `i`: what differs between runs is in the tape's memory. -/
def ixCells (i : Nat) (x : Ix) : List Cell :=
  (List.range x.data.size).map fun j => if x.vary.any fun v => v.1 ≤ j ∧ j < v.1 + v.2 then .src (ixAt i + j) else .k (x.data.get! j)

/-- What `Shape.keep` does with the return data. -/
def keepX (X : XEnv) (τ : XSt) : TM XSt :=
  match X.T.ret with
  | none => pure τ
  | some (n, p) =>
    match τ.ret with
    | some cs => do
      ensure (n ≤ 1024 ∧ cs.length = n ∧ τ.retPid = p) "return data"
      setAcct X τ retAt cs
    | none => fail "return data not known"

/-- The instructions from the `i`-th on, from where the last one left the accounts. `false`: the last one
returned the error `code`. -/
def runAll (X : XEnv) (code : UInt64) : Nat → List Ix → XSt → TM (Bool × XSt)
  | _, [], τ => pure (true, τ)
  | i, x :: xs, τ => do
    let r ← program X stepLimit (10 - X.T.depth) (some (X.T.top i)) (fun _ => 2 ^ 24 - 8) x.pid (x.accts.toList.map X.T.useOf) (ixCells i x) τ
    if r.1 = 0 then runAll X code (i + 1) xs (← keepX X r.2)
    else do
      ensure (r.1 = code) s!"result {r.1} of instruction {i}, recorded {code}"
      return (false, r.2)

/-- The value the tape gives as the transaction's compute units. -/
def unitsAt : List FissionOp → Option Nat → Option Nat
  | [], u => u
  | .out a slot :: l, u => unitsAt l (if slot = 0 then some a else u)
  | _ :: l, u => unitsAt l u

def trueGuards (vals : Array Atom) (ops : List FissionOp) : List Atom :=
  ops.filterMap fun o => match o with | .guard a true => some (opnd vals a) | _ => none

def storesMatch (X : XEnv) (τ : XSt) : List StoreAt → TM Unit
  | [] => pure ()
  | s :: l => do
    let b ← storeOk X τ s
    ensure (b = true) (s!"a store differs at slot {slotOf s.a} + {s.a % 2 ^ 24}, width {s.w.bytes}")
    storesMatch X τ l

/-- What the tape leaves is what the programs leave. -/
def finish (X : XEnv) (τ : XSt) (ok : Bool) (ss : List StoreAt) : TM Unit :=
  if ok then do
    storesMatch X τ ss
    let dead ← deadOf X τ (List.range X.T.accts.size)
    let t ← table
    ensure (allStored X t dead ss τ = true) "a write without a store"
  else ensure (ss.isEmpty = true) "stores of a transaction that failed"

/-- The windows lie in the accounts' data. -/
def winsKnown (T : Shape) (ws : Array Win) : Bool := ws.all fun W =>
  W.fixedAt || (slotOf W.zlo = slotOf W.zhi && slotOf W.zlo ≠ 192 && (T.accts.size ≤ slotOf W.zlo || W.zhi % 2 ^ 24 ≤ 8 + (T.acct (slotOf W.zlo)).dlen))

/-- The accounts fit the memory's slots. -/
def shapeOk (T : Shape) : Bool := T.accts.size ≤ 125 && T.accts.all fun x => x.dlen + 8 ≤ 2 ^ 24

/-- The tape's values, and what holds for the whole check: what its guards say, its windows and its calls. -/
def envTM (Ps : Array Prog) (c : Cert) : TM (Array Atom × XEnv) := do
  ensure (tapeOk c.tape = true) "form"
  ensure (shapeOk c.shape = true) "accounts"
  let ops := c.tape.ops.toList
  let vals ← canon c.tape ops (c.tape.consts.map .k)
  let tab ← table
  let facts := factsOf tab vals ops {}
  let some ws := (c.wins.toList.filter fun h => h.first < h.last).mapM (winOf ops tab vals) | fail "a window that no RANGE bears out"
  let reps ← repsOf facts ws.toArray (pairs ws.length) (List.range ws.length)
  let wins := withReps ws.toArray reps
  allApart facts wins (pairs wins.size)
  ensure (winsKnown c.shape wins = true) "a window past the end of its account"
  return (vals, { Ps := Ps, facts := facts, wins := wins, calls := (callsOf c.tape vals).toArray, T := c.shape, tapeNodes := tab.nodes.size })

def certifyTM (Ps : Array Prog) (c : Cert) : TM Unit := do
  let (vals, X) ← envTM Ps c
  let ops := c.tape.ops.toList
  let (ok, τ) ← runAll X c.code 0 c.shape.ixs.toList { pc := 0, regs := #[], stk0 := 0 }
  ensure (ok = decide (c.code = 0)) "an error was recorded, and there is none"
  let t ← table
  let some u := unitsAt ops none | fail "compute units"
  ensure (unitsOk c.tape t (trueGuards vals ops) τ (opnd vals u) c.limit c.limit = true) "compute units"
  let ss ← ofExcept (storesOf X vals ops)
  finish X τ ok ss

/-- Why not, if not. -/
def certify? (Ps : Array Prog) (c : Cert) : Except String Unit :=
  match (certifyTM Ps c).run {} with
  | .ok (_, t) => if t.wf then .ok () else .error "table"
  | .error e => .error e

/-- **The check.** -/
def certifyFissionTape (Ps : Array Prog) (c : Cert) : Bool :=
  match certify? Ps c with
  | .ok _ => true
  | .error _ => false

/-- Where the tape's memory has the compute units the transaction may take: after the clock (`FX_AT_LIMIT`). -/
def limitAt : Nat := clockAt + 40

/-- A guard compares the units with that limit. -/
def limitGuarded (t : FissionTape) : Bool :=
  match unitsAt t.ops.toList none with
  | none => false
  | some u => t.ops.toList.any fun o => match o with
    | .guard a true => decide (t.consts.size ≤ a) && match t.ops[a - t.consts.size]! with
      | .bin .leu x y => decide (x = u) && decide (t.consts.size ≤ y) && decide (t.ops[y - t.consts.size]! = .load .b8 limitAt)
      | _ => false
    | _ => false

/-! ## Reading a certificate -/

structure Rd where
  w : ByteArray
  i : Nat := 0

abbrev RM := StateT Rd (Except String)

def rd : RM UInt64 := fun r =>
  if 8 * r.i + 8 ≤ r.w.size then .ok (Sbpf.readU64LE r.w (8 * r.i), { r with i := r.i + 1 }) else .error "short certificate"

def rdN : RM Nat := do return (← rd).toNat

def rdW : RM MemWidth := do
  match widthOf (← rdN) with
  | some w => pure w
  | none => throw "width"

def many (n : Nat) (x : RM α) : RM (Array α) := do
  let mut a := #[]
  for _ in List.range n do a := a.push (← x)
  return a

/-- `n` bytes, padded to words. -/
def rdBytes (n : Nat) : RM ByteArray := do
  let r ← get
  if 8 * r.i + n > r.w.size then throw "bytes"
  set { r with i := r.i + (n + 7) / 8 }
  return r.w.extract (8 * r.i) (8 * r.i + n)

def rdAcct : RM Acct := do
  let fl ← rd
  let prog ← rdN
  let dlen ← rdN
  let rent ← rd
  let key ← rdBytes 32
  let owner ← rdBytes 32
  return { key := if fl &&& 1 ≠ 0 then some key else none, owner, dlen, rent
           exec := fl &&& 2 ≠ 0, signer := fl &&& 4 ≠ 0, writable := fl &&& 8 ≠ 0, prog := if fl &&& 16 ≠ 0 then some prog else none }

def rdIx : RM Ix := do
  let pid ← rdN
  let na ← rdN
  let nd ← rdN
  let nv ← rdN
  let a ← rdBytes na
  let data ← rdBytes nd
  let vary ← many nv do return (← rdN, ← rdN)
  return { pid, accts := a.data.map (·.toNat), data, vary }

def parse (w : ByteArray) : Except String Cert := (·.1) <$> (go.run { w })
where go : RM Cert := do
  unless (← rd) = 5 do throw "version"
  let limit ← rdN
  let heap ← rdN
  let code ← rd
  let depth ← rdN
  unless 1 ≤ depth ∧ depth ≤ 9 do throw "depth"
  let rets ← rd
  let retLen ← rdN
  let retPid ← rdBytes 32
  let rentVar ← rdBytes 17
  let na ← rdN
  let ni ← rdN
  let nw ← rdN
  let nc ← rdN
  let no ← rdN
  let ncall ← rdN
  let nro ← rdN
  let accts ← many na rdAcct
  let ixs ← many ni rdIx
  let wins ← many nw do
    let root ← rd
    let v ← rd
    let first ← rdN
    let last ← rdN
    let wrote ← rd
    let nth ← rdN
    return { root, lo := (Int64.ofInt (Int32.ofUInt32 v.toUInt32).toInt).toUInt64, span := v >>> 32, first, last, wrote := wrote != 0, nth }
  let consts ← many nc rd
  let ops ← many no do
    let x ← rd
    let y ← rd
    match decodeOp x y with
    | some o => pure o
    | none => throw s!"operation {x % 256}"
  let calls ← many ncall do
    let kind ← rdN
    let seeds ← rdN
    let mask ← rdN
    let derive ← match kind with
      | 0 => pure none
      | 1 => pure (some (true, seeds))
      | 2 => pure (some (false, seeds))
      | _ => throw "derivation"
    let prog ← rdN
    let entry ← rdN
    let r10 ← rd
    let ownLo ← rd
    let regs ← many 5 rdN
    let ni ← rdN
    let nout ← rdN
    let ins ← many ni do return (← rd, ← rdW, ← rdN)
    let outs ← many nout do return (← rd, ← rdW)
    if derive.isSome then return { prog, entry, r10, ownLo, regs, ins, outs, derive }
    -- an output at an address up to 5 is what the callee leaves in that register; those come last
    return { prog, entry, r10, ownLo, regs, ins, outs := outs.filter (5 < ·.1), derive
             rets := ((outs.filter (·.1 ≤ 5)).map (·.1.toUInt8)).toList, unread := (List.range 5).filter mask.testBit }
  let ros ← many nro rdN
  return { tape := { consts, ops, calls, ros }, shape := { accts, ixs, heap, rentVar, depth, ret := if rets = 0 then none else some (retLen, if retLen = 0 then .empty else retPid) }, wins, limit, code }

/-- A program from its ELF file, as the compiler's C interface loads it. -/
def progOf (elf : ByteArray) : Except String Prog :=
  match Trjitt.ElfReloc.loadRelocatedElf elf with
  | .error e => .error e
  | .ok rel =>
    match Version.ofFlags rel.eFlags with
    | none => .error "version"
    | some ver =>
      match verifyProgramWithConfig ver rel.text rel.entryPc { textVaddr := rel.textVaddr } with
      | .error _ => .error "verifier"
      | .ok p => .ok { p := p, ro := rel.rodata, roVaddr := rel.rodataVaddr }

/-- The check as the C interface asks for it (`trjitt_certify_fission_tape`): programs as `progOf` gives them, the
certificate as words. 1: accepted. 0: refused. 2: not to be read. -/
def certifyWords (Ps : Array Prog) (w : ByteArray) : UInt32 :=
  match parse w with
  | .ok c => if certifyFissionTape Ps c && limitGuarded c.tape then 1 else 0
  | .error _ => 2

end Trjitt.Decompile.FissionCert
