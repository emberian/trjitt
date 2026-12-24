import Trjitt.Decompile.FissionTapeExec

/-!
# Inner calls and builtins in the checker

`program` runs a program of the transaction symbolically, as `runProgram` (`FissionTx.lean`) runs it on
the machine: it lays its input out, starts it, and when it calls, reads what it asks for from the
symbolic memory with the same `parseCall`. The accounts' bytes, the facts and the windows are the ones
of the whole transaction; only registers, stack, heap and what else is in the input are a program's own.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn)

/-- What `word` needs to know of an instruction, where there is none. -/
def noFrame (X : XEnv) : FEnv :=
  { X := X, P := ⟨default, .empty, 0⟩, pi := 0, f := default, cx := ctxOf ⟨default, .empty, 0⟩ default, cpi := fun _ _ => fail "no program", self := .empty }

/-! ## The accounts' bytes -/

/-- The accounts' bytes `a, …, a + n - 1`, at fixed places. -/
def acctCells (X : XEnv) (τ : XSt) (a n : Nat) : TM (List Cell) := do
  ensure ((List.range n).all (fun i => clearOf X false (a + i)) = true) s!"account bytes {a} in reach of a window"
  return (List.range n).map fun i => (τ.fixed[a + i]?).getD (X.org (a + i))

/-- The word there, when the facts give it. -/
def acctKnown (X : XEnv) (τ : XSt) (a n : Nat) : TM UInt64 := do
  let cs ← acctCells X τ a n
  let x ← word (noFrame X) cs
  let t ← table
  match X.facts.value t x with
  | some v => pure v
  | none => fail s!"account bytes {a} not known"

def knownLen (X : XEnv) (τ : XSt) (t : Nat) : TM Nat := do return (← acctKnown X τ (metaAt t + 32) 8).toNat

def putCells : Nat → List Cell → Std.HashMap Nat Cell → Std.HashMap Nat Cell
  | _, [], m => m
  | a, c :: cs, m => putCells (a + 1) cs (m.insert a c)

def setAcct (X : XEnv) (τ : XSt) (a : Nat) (cs : List Cell) : TM XSt := do
  ensure ((List.range cs.length).all (fun i => clearOf X true (a + i)) = true) s!"store to account bytes {a}, in reach of a window"
  return { τ with fixed := putCells a cs τ.fixed }

/-! ## Reading a caller's memory -/

/-- Account `t`'s address. -/
def keyCells (X : XEnv) (t : Nat) : List Cell :=
  match (X.T.acct t).key with
  | some k => (List.range 32).map fun j => .k (k.get! j)
  | none => (List.range 32).map fun j => .src (keyAt t + j)

/-- The values are the same, as far as is known. -/
def sameVal (X : XEnv) (x y : Atom) : TM Bool := do
  if x = y then return true
  let t ← table
  if (X.facts.value t x).isSome ∧ X.facts.value t x = X.facts.value t y then return true
  let a ← bin .eq x y
  let t ← table
  if X.facts.decide t a = some true then return true
  let b ← bin .eq y x
  let t ← table
  return X.facts.decide t b = some true

/-- The first `8 * n` cells of each hold the same. -/
def sameCells (X : XEnv) (a b : List Cell) : Nat → TM Bool
  | 0 => pure true
  | n + 1 => do
    let x ← word (noFrame X) ((a.drop (8 * n)).take 8)
    let y ← word (noFrame X) ((b.drop (8 * n)).take 8)
    if ← sameVal X x y then sameCells X a b n else pure false

/-- Account `t` has the address `cs`, as far as is known. -/
def keyIs (X : XEnv) (t : Nat) (cs : List Cell) : TM Bool := if cs.length = 32 then sameCells X (keyCells X t) cs 4 else pure false

def firstKey (X : XEnv) (b : List Cell) : List Nat → TM Nat
  | [] => fail "no account with this address"
  | t :: ts => do if ← keyIs X t b then pure t else firstKey X b ts

/-- The account whose address the cells start with, if they are one. -/
def srcAcct (cs : List Cell) : Nat := match cs.head? with
  | some (.src a) => (a - keyAt 0) / 32
  | _ => 0

/-- Which of the accounts `ts` has the address at `p`. -/
def whoseKey (F : FEnv) (τ : XSt) (ts : List Nat) (p : UInt64) : TM Nat :=
  match Sym.readRegion F.cx p 32 with
  | none => fail "address fault"
  | some (r, o) => do
    let cs ← ofExcept (readCells F τ (.flat r o) 0 32)
    let t := srcAcct cs
    let t ← pick (t < F.X.T.accts.size ∧ (F.X.T.acct t).key = none ∧ cs = (List.range 32).map fun j => .src (keyAt t + j))
      (pure t) (firstKey F.X cs ts)
    ensure (t ∈ ts ∧ t < F.X.T.accts.size) "an account the caller does not have"
    return t

/-- The address that the `i`-th of the descriptors `D` of seeds gives the program `self`. -/
def signerCells (F : FEnv) (τ : XSt) (self D : ByteArray) (i : Nat) : TM (List Cell) := do
  ensure (u64 D (i * 16 + 8) ≤ 16) "seeds"
  let S ← knownSlice F τ (u64 D (i * 16)) (u64 D (i * 16 + 8) * 16)
  let n := (u64 D (i * 16 + 8)).toNat
  ensure (self.size = 32) "program"
  let o ← derived F τ false ⟨S.toArray⟩ n ((List.range 32).map fun j => .k (self.get! j))
  match o with
  | some j => rawCells F 4 (F.X.calls[j]!.at' + 1)
  | none => do
    let sd ← knownSeeds F τ ⟨S.toArray⟩ n 0 .empty
    match signerOf sd self with
    | none => fail "a signer that is no address"
    | some h => return (List.range 32).map fun j => .k (h.get! j)

def signersX (F : FEnv) (τ : XSt) (self D : ByteArray) : Nat → Nat → TM (List (List Cell))
  | 0, _ => pure []
  | k + 1, i => do
    let c ← signerCells F τ self D i
    let l ← signersX F τ self D k (i + 1)
    return c :: l

def someKey (X : XEnv) (t : Nat) : List (List Cell) → TM Bool
  | [] => fail "a signature that is not known"
  | b :: l => do if ← keyIs X t b then pure true else someKey X t l

def checkLook (F : FEnv) (L : Lay) (τ : XSt) : Look TM where
  slice p n := do return ⟨(← knownSlice F τ p n).toArray⟩
  records sz keep p n := do return ⟨(← knownRecords F τ sz keep p n).toArray⟩
  acct p := whoseKey F τ (L.slots.toList.map (·.use.t)) p
  signers self S n := do let _ ← signersX F τ self S n 0
  signed self S n t := do someKey F.X t (← signersX F τ self S n 0)
  len t := knownLen F.X τ t
  no e := fail e

/-! ## The System program -/

def lamAtom (X : XEnv) (τ : XSt) (t : Nat) : TM Atom := do word (noFrame X) (← acctCells X τ (t * 2 ^ 24) 8)

def setWord (X : XEnv) (τ : XSt) (a : Nat) (x : Atom) : TM XSt := do
  let t ← table
  setAcct X τ a ((List.range 8).map fun i => storeCell (noFrame X) t x i)

/-- The account belongs to the System program and has no data. -/
def isPlain (X : XEnv) (τ : XSt) (t : Nat) : TM Unit := do
  let l ← knownLen X τ t
  let cs ← acctCells X τ (metaAt t) 32
  ensure (l = 0 ∧ cs = (List.range 32).map fun _ => .k 0) "an account that is not a plain one"

def sure (X : XEnv) (x : Atom) (why : String) : TM Unit := do
  let t ← table
  ensure (X.facts.decide t x = some true) why

def moveLamports (X : XEnv) (τ : XSt) (a b : Nat) (n : Atom) : TM XSt := do
  isPlain X τ a
  let la ← lamAtom X τ a
  let lb ← lamAtom X τ b
  sure X (← bin .leu n la) "a transfer that may be too large"
  let s ← bin .add lb n
  sure X (← bin .leu lb s) "a balance that may overflow"
  if a = b then return τ else
    let d ← bin .sub la n
    setWord X (← setWord X τ (a * 2 ^ 24) d) (b * 2 ^ 24) s

def wordAt (X : XEnv) (ds : List Cell) (o n : Nat) : TM Atom := word (noFrame X) ((ds.drop o).take n)

def knownAt (X : XEnv) (ds : List Cell) (o n : Nat) : TM UInt64 := do
  let x ← wordAt X ds o n
  let t ← table
  match X.facts.value t x with
  | some v => pure v
  | none => fail "instruction data not known"

def newData (X : XEnv) (lim : Nat → Nat) (τ : XSt) (t : Nat) (n : UInt64) : TM XSt := do
  isPlain X τ t
  ensure (n ≤ 65536 ∧ n.toNat ≤ lim t) "a large new account"
  let τ ← setAcct X τ (t * 2 ^ 24 + 8) (List.replicate n.toNat (.k 0))
  setAcct X τ (metaAt t + 32) ((List.range 8).map fun i => .k (byteOf n i))

/-- `overdrawn`, where the facts say so. -/
def overdrawnX (X : XEnv) (τ : XSt) (uses : List Use) (ds : List Cell) : TM Bool :=
  match uses[0]?, uses[1]? with
  | some u, some v =>
    if 12 ≤ ds.length ∧ u.signer ∧ u.writable ∧ v.writable then do
      let op ← knownAt X ds 0 4
      if op = 2 then
        let la ← lamAtom X τ u.t
        let c ← bin .leu (← wordAt X ds 4 8) la
        let t ← table
        if X.facts.decide t c = some false then do
          isPlain X τ u.t
          return true
        else return false
      else return false
    else pure false
  | _, _ => pure false

/-- `system` on symbolic data `ds`. -/
def systemX (X : XEnv) (lim : Nat → Nat) (τ : XSt) (uses : List Use) (ds : List Cell) : TM XSt := do
  let some u := uses[0]? | fail "accounts"
  ensure (4 ≤ ds.length) "instruction data"
  let op ← knownAt X ds 0 4
  if op = 0 then
    let some v := uses[1]? | fail "accounts"
    ensure (52 ≤ ds.length ∧ u.signer ∧ u.writable ∧ v.signer ∧ v.writable ∧ u.t ≠ v.t) "create"
    let z ← acctKnown X τ (v.t * 2 ^ 24) 8
    ensure (z = 0) "an account that exists"
    let τ ← moveLamports X τ u.t v.t (← wordAt X ds 4 8)
    let τ ← newData X lim τ v.t (← knownAt X ds 12 8)
    let cs ← acctCells X τ (metaAt v.t) 32
    ensure (cs = (List.range 32).map fun _ => .k 0) "owner"
    setAcct X τ (metaAt v.t) ((ds.drop 20).take 32)
  else if op = 2 then
    let some v := uses[1]? | fail "accounts"
    ensure (12 ≤ ds.length ∧ u.signer ∧ u.writable ∧ v.writable) "transfer"
    moveLamports X τ u.t v.t (← wordAt X ds 4 8)
  else fail s!"System instruction {op}"

/-! ## Programs -/

def lensOf (X : XEnv) (τ : XSt) : List Nat → List (Nat × Nat) → TM (List (Nat × Nat))
  | [], l => pure l
  | t :: ts, l => if (l.lookup t).isSome then lensOf X τ ts l else do lensOf X τ ts ((t, ← knownLen X τ t) :: l)

def lenIn (l : List (Nat × Nat)) (t : Nat) : Nat := (l.lookup t).getD 0

/-- The accounts' bytes that a program called with account `t` may see. -/
def piecesOf (T : FissionCert.Shape) (lim : Nat → Nat) (t : Nat) : List (Nat × Nat) :=
  (if (T.acct t).key.isSome then [] else [(keyAt t, 32)]) ++ [(metaAt t, 32), (metaAt t + 32, 8), (t * 2 ^ 24, 8), (t * 2 ^ 24 + 8, lim t)]

def within (p q : Nat × Nat) : Bool := p.2 = 0 ∨ (q.1 ≤ p.1 ∧ p.1 + p.2 ≤ q.1 + q.2)

def ownSlots (L : Lay) : List Nat := L.slots.toList.filterMap fun s => if s.dup.isSome then none else some s.use.t

/-- The byte is in one of the ranges `(from, to)`. -/
def pastOf (gone : List (Nat × Nat)) (a : Nat) : Bool := gone.any fun q => q.1 ≤ a && a < q.2

/-- After a program called with `uses`: zeros past the end of its accounts' data. -/
def settleX (X : XEnv) (lim : Nat → Nat) (uses : List Use) (L : Lay) (τ : XSt) : TM XSt := do
  let ts := ownSlots L
  let ls ← lensOf X τ ts []
  ensure (ts.all (fun t => lenIn ls t ≤ L.roomOf t && L.roomOf t ≤ lim t && L.roomOf t + 8 ≤ 2 ^ 24 && t < X.T.accts.size && t < 126 && uses.any fun u => u.t = t) = true)
    "an account outgrew its room"
  let gone := ts.map fun t => (t * 2 ^ 24 + 8 + lenIn ls t, t * 2 ^ 24 + 8 + L.roomOf t)
  -- a window stays before the end of its account
  ensure (X.wins.all (fun W => W.fixedAt || gone.all fun q => W.zhi ≤ q.1 || q.2 ≤ W.zlo) = true) "a window into an account that shrank"
  let cut := ts.flatMap fun t => (List.range ((X.T.acct t).dlen - lenIn ls t)).map fun i => t * 2 ^ 24 + 8 + lenIn ls t + i
  ensure (cut.all (fun a => clearOf X true a) = true) "a window into an account that shrank"
  let fixed := bif τ.fixed.all (fun a c => !pastOf gone a || c == .k 0) then τ.fixed else τ.fixed.map fun a c => bif pastOf gone a then .k 0 else c
  return { τ with fixed := cut.foldl (fun m a => bif pastOf gone a then m.insert a (.k 0) else m) fixed }

/-- The lengths that `τ0` has, where the caller keeps them. -/
def giveBackX (F : FEnv) (τ0 : XSt) : List (Nat × UInt64) → XSt → TM XSt
  | [], τ => pure τ
  | q :: l, τ => do
    let n ← knownLen F.X τ0 q.1
    let some (r, o) := Sym.writeRegion F.cx q.2 8 | fail "length fault"
    giveBackX F τ0 l (← ofExcept (writeCells F (.flat r o) 0 ((List.range 8).map fun i => .k (byteOf n.toUInt64 i)) τ))

/-- The data of a call. -/
def callData (F : FEnv) (τ : XSt) (p n : UInt64) : TM (List Cell) :=
  if n = 0 then pure [] else
    match Sym.readRegion F.cx p n with
    | some (r, o) => ofExcept (readCells F τ (.flat r o) 0 n.toNat)
    | none => fail "instruction data fault"

/-- How a program is run: the room of its caller's accounts, its account, its accounts, its data and where
it starts from. It gives what the program returned and where it left things. -/
abbrev Runner := (Nat → Nat) → Nat → List Use → List Cell → XSt → TM (UInt64 × XSt)

/-- A caller's state `τ` after a call that ended in `ρ`. -/
def XSt.after (τ ρ : XSt) : XSt :=
  { τ with pc := τ.pc + 1, fixed := ρ.fixed, moved := ρ.moved, used := ρ.used, hops := ρ.hops, calls := ρ.calls, ret := ρ.ret, retPid := ρ.retPid }

/-- A caller whose call ended in `ρ` with the error `r0`: it ends there, with that error. -/
def XSt.endedBy (τ ρ : XSt) (r0 : UInt64) : XSt := { τ.put 0 (.k r0) with used := ρ.used, hops := ρ.hops, calls := ρ.calls }

/-- An inner call of the program that runs in `F`, entered with `L`. -/
def cpiX (F : FEnv) (L : Lay) (run : Runner) (τ : XSt) (rust : Bool) : TM Next := do
  let a ← pin F τ 1
  let b ← pin F a.2 2
  let c ← pin F b.2 3
  let d ← pin F c.2 4
  let e ← pin F d.2 5
  let q ← parseCall (checkLook F L e.2) F.X.T L rust a.1 b.1 c.1 d.1 e.1
  let ds ← callData F e.2 q.data q.dataLen
  ensure (q.uses.all (fun u => (piecesOf F.X.T L.roomOf u.t).all fun p => F.f.spans.toList.any fun s => within p (s.at', s.len)) = true) "accounts of a call"
  let r ← run L.roomOf q.pid q.uses ds { e.2 with used := e.2.used + 1 + q.cost }
  if r.1 = 0 then
    let τ ← giveBackX F r.2 q.back (e.2.after r.2)
    return .go (τ.put 0 (.k 0))
  else return .done (e.2.endedBy r.2 r.1)

def padAt (o : Nat) : List Cell → Std.HashMap Nat Cell := fun ds => putCells o ds {}

/-- The frame of a program is in order, and one called by another sees no accounts but the ones of the call. -/
def frameOk (X : XEnv) (f : Frame) (inner : Bool) (lim : Nat → Nat) (uses : List Use) : Prop :=
  f.Ok ∧ (∀ W ∈ X.wins.toList, f.WinOk W) ∧
    (inner = true → ∀ s ∈ f.spans.toList, uses.any (fun u => (piecesOf X.T lim u.t).any fun p => within (s.at', s.len) p) = true)

instance : Decidable (frameOk X f inner lim uses) := by unfold frameOk; infer_instance

/-- The frame the checker starts a program in. -/
def frameFor (top : Option (Lay → Frame)) (L : Lay) : Frame := match top with | some mk => mk L | none => L.frame

def budgetX (τ : XSt) : XSt := { τ with used := τ.used + 150, ret := some [], retPid := .empty }

/-- Account `pid`'s program. `top`: the frame of a transaction's own instruction. -/
def program (X : XEnv) (fuel : Nat) : Nat → Option (Lay → Frame) → Runner
  | left, top, lim, pid, uses, ds, τ =>
    match (X.T.acct pid).prog with
    | none =>
      if (X.T.acct pid).key = some BUDGET then pure (0, budgetX τ)
      else if (X.T.acct pid).key = some SYSTEM then do
        if ← overdrawnX X (budgetX τ) uses ds then return (1, budgetX τ)
        return (0, ← systemX X lim (budgetX τ) uses ds)
      else fail "a builtin that is not modelled"
    | some i =>
      match X.Ps[i]?, left with
      | some P, left + 1 => do
        let ls ← lensOf X τ (uses.map (·.t)) []
        let L := layOut X.T (lenIn ls) lim uses pid i P.p.version ds.length
        let f := frameFor top L
        ensure (frameOk X f top.isNone lim uses ∧ L.dataOff + ds.length ≤ f.base.size) "frame layout"
        let F0 : FEnv := { X := X, P := P, pi := i, f := f, cx := ctxOf P f, cpi := fun _ _ => fail "no calls", self := (X.T.acct pid).key.getD .empty, height := 9 - left }
        let F : FEnv := { F0 with cpi := cpiX F0 L (program X fuel left none) }
        let t ← run F fuel { τ with
          pc := P.p.entryPc, regs := f.regs.map (some ∘ .k), frames := #[], stack := {}, stk0 := f.stack, heap := {}, ret := some [], retPid := .empty
          pad := if top.isSome then {} else padAt L.dataOff ds }
        let r ← t.reg 0
        let tb ← table
        match X.facts.value tb r with
        | some v => if v = 0 then return (0, ← settleX X lim uses L t) else return (v, t)
        | none => fail "result not known"
      | _, _ => fail "program"

end Trjitt.Decompile.FissionCert
