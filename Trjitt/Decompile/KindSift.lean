-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindTrim

/-!
# Questions whose answers are known

A graph asks what the program asked, in the program's order: is this byte at most 5, is it at most 7, is it 8, ... is it 25? and between two questions it loads a word. The
machine pays for that: a load takes a dozen instructions to find its region, once for all loads at one pointer that no question stands between, and every question ends such
a run. `sift` goes through a tree from its top and

* does the loads at one pointer together (`more`), and asks for all equalities at once (`equals`, `GTree.demand`): one word that must be zero;
* does stores later (`Facts.owed`): behind the questions and beside other stores, so that a run that ends in a miss has often stored nothing;
* writes the value that a variable must have wherever the variable was;
* asks first for the narrowest of several bounds (`tight`);
* leaves out questions that are answered by what was asked before (`Facts`), and operations on constants or that were done before.

What `more`, `equals` and `tight` propose nobody has to trust: one more load or question can only make one more miss. At the start of a node its bounds are known: whoever
jumps there has to know them, or asks (`KSt.prove`). `sift_answers`: **the answers that are left are the graph's**.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- What is known on the way through a tree, in its new variables. -/
structure Facts where
  /-- Bounds; nothing else of the state is used. -/
  σ : KSt
  /-- Operations that were done, and what they gave. -/
  done : List (Bool × Bool × AluOp × Vl × Vl × Vl) := []
  /-- Words of the memory as it is now. -/
  loads : List (MemWidth × Vl × Vl) := []
  /-- Questions that were answered with no. -/
  nots : List (JmpCond × Vl × Vl) := []
  /-- Stores that are not done yet, in their order: addresses and values. The memory of the old graph has them, that of the new one not. -/
  owed : List (MemWidth × Vl × Vl) := []

/-- Nothing is known. -/
def KSt.blankSlate : KSt := { pc := 0, regs := #[], frames := [], units := .none, cells := [], stale := [], bnds := [], zero := [], n := 0 }

/-- `a + d ≤ b`, as numbers, is known. -/
def KSt.less (σ : KSt) (a b : Vl) (d : Nat) : Bool :=
  match σ.span a, σ.span b with
  | some (l, h), some (l', _) => decide (h + d ≤ l') || match a, b with
    | .v i _, .v j _ => decide (i = j ∧ l + d ≤ l')
    | _, _ => false
  | _, _ => false

/-- The answer to a question, if the ranges of its operands give one. -/
def KSt.answer (σ : KSt) (w32 : Bool) (c : JmpCond) (a b : Vl) : Option Bool :=
  match a, b with
  | .k x, .k y => some (jccV w32 c x y)
  | a, b =>
    if w32 then none else
    if a = b ∧ (c = .eq ∨ c = .ge ∨ c = .le) then some true else if a = b ∧ (c = .ne ∨ c = .gt ∨ c = .lt) then some false else
    match c with
    | .gt => if σ.less b a 1 then some true else if σ.less a b 0 then some false else none
    | .ge => if σ.less b a 0 then some true else if σ.less a b 1 then some false else none
    | .lt => if σ.less a b 1 then some true else if σ.less b a 0 then some false else none
    | .le => if σ.less a b 0 then some true else if σ.less b a 1 then some false else none
    | .eq => if σ.less a b 1 || σ.less b a 1 then some false else none
    | .ne => if σ.less a b 1 || σ.less b a 1 then some true else none
    | _ => none

/-- Ask, if the answer is not known: `yes` is a miss. -/
def KSt.ask (σ : KSt) (c : JmpCond) (a b : Vl) (k : GTree) : GTree := if σ.answer false c a b = some false then k else .br false c a b .miss k

/-- Ask for what is not known of the bounds `l`, where the parameters are `args`. -/
def KSt.prove (σ : KSt) (args : Array Vl) : List Bnd → GTree → GTree
  | [], k => k
  | b :: l, k => σ.ask .lt (b.a.sub args) (.k b.lo) (σ.ask .gt (b.a.sub args) (.k b.hi) (σ.prove args l k))

/-- With what was asked before. -/
def Facts.answer (K : Facts) (w32 : Bool) (c : JmpCond) (a b : Vl) : Option Bool :=
  match K.σ.answer w32 c a b with
  | some r => some r
  | none => if w32 then none else K.nots.findSome? fun q => (asks q.1 q.2.1 q.2.2 c a b).map (!·)

/-- The word that a load would give, if it is known. -/
def Facts.word (K : Facts) (w : MemWidth) (a : Vl) : Option Vl := (K.loads.find? fun q => q.1 = w && q.2.1 = a).map (·.2.2)

/-- What must be equal wherever the tree does not miss, as far as some steps show, and with what is there already: the constant is the second. Advice. -/
def GTree.equals (K : Facts) : Nat → GTree → Ren → Array (Vl × Vl) → Array (Vl × Vl)
  | 0, _, _, l => l
  | n + 1, t, ν, l =>
    let note (a b : Vl) : Array (Vl × Vl) := match ν.vl a, ν.vl b with
      | some a, some b =>
        let q := match a with | .k _ => (b, a) | _ => (a, b)
        if l.size ≥ 8 || l.contains q || (K.answer false .ne a b).isSome then l else l.push q
      | _, _ => l
    match t with
    | .op (.store ..) k => k.equals K n ν l
    | .op (.load w a) k => k.equals K n (ν.push ((ν.vl a).bind (K.word w))) l
    | .op _ k => k.equals K n (ν.push none) l
    | .br false .ne a b .miss k => k.equals K n ν (note a b)
    | .br false .eq a b k .miss => k.equals K n ν (note a b)
    | .br _ _ _ _ .miss k => k.equals K n ν l
    | .br _ _ _ _ k .miss => k.equals K n ν l
    | _ => l

/-- At a question that may miss: the equalities to ask for first, if they have to do with it. Advice. -/
def GTree.wants (t : GTree) (ν : Ren) (K : Facts) : List (Vl × Vl) := match t with
  | .br _ c a b y m =>
    let miss := match y, m with | .miss, _ => true | _, .miss => true | _, _ => false
    if !miss then [] else
    let l := t.equals K 60 ν #[]
    let near (x : Vl) : Bool := match ν.vl x with | some (.v i _) => l.any fun q => (match q.1 with | .v j _ => i == j | _ => false) || (match q.2 with | .v j _ => i == j | _ => false) | _ => false
    if c == .ne || c == .eq || near a || near b then l.toList else []
  | _ => []

/-- A question that ends in a miss as a bound: `true`: `a ≤ u`; `false`: `u ≤ a`. -/
def GTree.edge : GTree → Option (Bool × Vl × UInt64)
  | .br false c a (.k y) yes no =>
    let c := match yes, no with | .miss, _ => some c | _, .miss => negate c | _, _ => none
    match c with
    | some .gt => some (true, a, y)
    | some .ge => if y = 0 then none else some (true, a, y - 1)
    | some .lt => some (false, a, y)
    | some .le => if y = 0xffffffffffffffff then none else some (false, a, y + 1)
    | _ => none
  | _ => none

/-- Another load at the pointer of `a` that comes before anything is stored or the way parts. Advice. -/
def GTree.more (K : Facts) (a : Vl) : Nat → GTree → Ren → (low : List Nat) → Option (MemWidth × Vl)
  | 0, _, _, _ => none
  | n + 1, t, ν, low =>
    -- a pointer that is asked to be below the input
    let low := match t.edge with | some (true, .v i _, u) => if u < 0x400000000 && u ≥ 0x200000000 then i :: low else low | _ => low
    match t with
    | .op (.load w b) k => match ν.vl b with
      | some b => match K.word w b, b.behind a with
        | some x, _ => k.more K a n (ν.push (some x)) low
        | none, some d => if d < 1024 || d > 0 - 1024 then some (w, b) else k.more K a n (ν.push none) low
        | none, none => k.more K a n (ν.push none) low
      | none => k.more K a n (ν.push none) low
    | .op (.store _ b _) k => if (match b with | .k _ => true | .v i _ => low.contains i || (match (ν.vl b).bind K.σ.span with | some (_, h) => h < 0x400000000 | none => false)) then k.more K a n ν low else none
    | .op _ k => k.more K a n (ν.push none) low
    | .br _ _ _ _ .miss k => k.more K a n ν low
    | .br _ _ _ _ k .miss => k.more K a n ν low
    | _ => none

/-- The same for a load that was done, at a pointer into the input: only that is searched for. -/
def GTree.beside (K : Facts) (a : Vl) (t : GTree) (ν : Ren) : Option (MemWidth × Vl) := match a, K.σ.span a with
  | .v .., some (l, _) => if l ≥ 0x400000000 then t.more K a 40 ν [] else none
  | _, _ => none

/-! ### Asking for equalities -/

/-- What is zero if both are equal. -/
def GTree.differ (q : Vl × Vl) (n : Nat) (k : Vl → Nat → GTree) : GTree := if q.2 = .k 0 then k q.1 n else .op (.alu false false .xor q.1 q.2) (k (.v n 0) (n + 1))

/-- `acc` and all differences must be zero. -/
def GTree.zeros (k : Nat → GTree) : Vl → List (Vl × Vl) → Nat → GTree
  | acc, [], n => .br false .ne acc (.k 0) .miss (k n)
  | acc, q :: l, n => .differ q n fun x n => .op (.alu false false .or acc x) (GTree.zeros k (.v n 0) l (n + 1))

/-- Go on where all these are equal. -/
def GTree.demand (l : List (Vl × Vl)) (n : Nat) (k : Nat → GTree) : GTree := match l with
  | [] => k n
  | [q] => .br false .ne q.1 q.2 .miss (k n)
  | q :: l => .differ q n fun x n => .zeros k x l n

/-- The narrowest bound (`up`: from above) that the way goes on to ask for variable `i`: as an offset and a number. `best`: so far. Advice. -/
def GTree.tight (up : Bool) (i : Nat) : Nat → GTree → UInt64 × UInt64 → UInt64 × UInt64
  | 0, _, best => best
  | n + 1, t, best =>
    let best := match t.edge with
      | some (d, .v j c, u) => if d = up && i = j && (if up then u - c < best.2 - best.1 else best.2 - best.1 < u - c) then (c, u) else best
      | _ => best
    match t with
    | .op _ k => k.tight up i n best
    | .br _ _ _ _ .miss k => k.tight up i n best
    | .br _ _ _ _ k .miss => k.tight up i n best
    | _ => best

/-- There are more variables. -/
def Facts.at_ (K : Facts) (n : Nat) : Facts := { K with σ := { K.σ with n } }

/-- The new variable `i` is worth `z`. -/
def Facts.learn (K : Facts) (i : Nat) (z : UInt64) : Facts where
  σ := K.σ.learn i z
  done := K.done.map fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.1.put i z, q.2.2.2.2.1.put i z, q.2.2.2.2.2.put i z)
  loads := K.loads.map fun q => (q.1, q.2.1.put i z, q.2.2.put i z)
  nots := K.nots.map fun q => (q.1, q.2.1.put i z, q.2.2.put i z)
  owed := K.owed.map fun q => (q.1, q.2.1.put i z, q.2.2.put i z)

def Ren.learn (ν : Ren) (i : Nat) (z : UInt64) : Ren := ν.map (·.map (.put i z))

/-- What an answer says of two variables: the later one is worth the other and a number. `KSt.equal` takes the same one, so whoever follows the tree with the
program's state in hand (the code writer) finds the variable that he still has. -/
def twins (w32 : Bool) (c : JmpCond) (a b : Vl) (yes : Bool) : Option (Nat × Nat × UInt64) :=
  if w32 = false ∧ ((c = .eq ∧ yes = true) ∨ (c = .ne ∧ yes = false)) then match a, b with
    | .v i c, .v j d => if j < i then some (i, j, d - c) else if i < j then some (j, i, c - d) else none
    | _, _ => none
  else none

def Vl.twin (s : Option (Nat × Nat × UInt64)) (x : Vl) : Vl := match s with | some (i, j, z) => x.swap i j z | none => x
def Ren.twin (ν : Ren) (s : Option (Nat × Nat × UInt64)) : Ren := match s with | some (i, j, z) => ν.map (·.map (.swap i j z)) | none => ν
def Facts.twin (K : Facts) (s : Option (Nat × Nat × UInt64)) : Facts := match s with
  | some (i, j, z) => { K with
      σ := K.σ.swap i j z
      done := K.done.map fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.1.swap i j z, q.2.2.2.2.1.swap i j z, q.2.2.2.2.2.swap i j z)
      loads := K.loads.map fun q => (q.1, q.2.1.swap i j z, q.2.2.swap i j z)
      nots := K.nots.map fun q => (q.1, q.2.1.swap i j z, q.2.2.swap i j z)
      owed := K.owed.map fun q => (q.1, q.2.1.swap i j z, q.2.2.swap i j z) }
  | none => K

/-- These are equal: a variable that has to have some value has it. -/
def learnAll : Nat → List (Vl × Vl) → Ren → Facts → Ren × Facts
  | 0, _, ν, K => (ν, K)
  | _, [], ν, K => (ν, K)
  | f + 1, (a, b) :: l, ν, K => match a, b with
    | .v i c, .k y => learnAll f (l.map fun q => (q.1.put i (y - c), q.2.put i (y - c))) (ν.learn i (y - c)) (K.learn i (y - c))
    | a, b => let s := twins false .eq a b true
      learnAll f (l.map fun q => (q.1.twin s, q.2.twin s)) (ν.twin s) ({ K with nots := (.ne, a, b) :: K.nots }.twin s)

/-- Forget the words that a store may change. -/
def Facts.store (K : Facts) (w : MemWidth) (a : Vl) : Facts := { K with loads := K.loads.filter fun q => K.σ.apart q.2.1 q.1.bytes.toNat a w.bytes.toNat }

/-- A constant. -/
def Vl.fixed : Vl → Bool
  | .k _ => true
  | .v .. => false

/-- Nothing that is owed changes these bytes. -/
def Facts.free (K : Facts) (w : MemWidth) (a : Vl) : Bool := K.owed.all fun q => K.σ.apart a w.bytes.toNat q.2.1 q.1.bytes.toNat

/-- With all stores done. -/
def Facts.paid (K : Facts) : Facts := { K.owed.foldl (fun K q => K.store q.1 q.2.1) K with owed := [] }

/-- The stores that are owed, and then `k`. -/
def GTree.pay (l : List (MemWidth × Vl × Vl)) (k : GTree) : GTree := l.foldr (fun q k => .op (.store q.1 q.2.1 q.2.2) k) k

/-- Have the stores to be done here? Where the way ends or parts, before a load that may read them, and when there are many. -/
def GTree.due (t : GTree) (ν : Ren) (K : Facts) : Bool := !K.owed.isEmpty && match t with
  | .op (.load w a) _ => match ν.vl a with | some a => !K.free w a | none => true
  | .op (.store ..) _ => K.owed.length ≥ 8
  | .op .. => false
  | .br _ _ _ _ .miss _ | .br _ _ _ _ _ .miss | .miss => false
  | _ => true

/-- The state behind a question. -/
def Facts.side (K : Facts) (w32 : Bool) (c : JmpCond) (a b : Vl) (yes : Bool) : Facts :=
  { K with σ := K.σ.side w32 c a b yes, nots := match a, b with
    | .v .., .v .. => if w32 then K.nots else if yes then (match negate c with | some d => (d, a, b) :: K.nots | none => K.nots) else (c, a, b) :: K.nots
    | _, _ => K.nots }

/-- The narrowest bound of the kind that is asked for here, if there is a narrower one and it is not known. -/
def GTree.first (t : GTree) (ν : Ren) (K : Facts) : Option (JmpCond × Vl × UInt64) := match t.edge with
  | some (up, .v i c, u) =>
    let z := t.tight up i 60 (c, u)
    if z.1 = c && z.2 = u then none else match ν.vl (.v i z.1) with
      | some a => let c : JmpCond := if up then .gt else .lt; if K.answer false c a (.k z.2) = some false then none else some (c, a, z.2)
      | none => none
  | _ => none

/-- A value that was moved up by 32 bits and is moved down again, as compilers write an extension to 64 bits: it is what it was, if it has no more than 32 bits (31 where the
sign comes along). -/
def Facts.narrow (K : Facts) (w32 : Bool) (o : AluOp) (a b : Vl) : Option Vl :=
  if w32 = false ∧ b = .k 32 ∧ (o = .rsh ∨ o = .arsh) then
    (K.done.find? fun q => q.1 = false && q.2.2.1 = .lsh && q.2.2.2.2.1 = .k 32 && q.2.2.2.2.2 = a).bind fun q =>
      (K.σ.span q.2.2.2.1).bind fun s => if s.2 < 2 ^ 31 ∨ (o = .rsh ∧ s.2 < 2 ^ 32) then some q.2.2.2.1 else none
  else none

/-- One tree. `size j`: how many parameters node `j` has, `A j`: bounds for them; `n`: new variables so far. -/
def GTree.sift (ver : Version) (size : Nat → Nat) (A : Nat → List Bnd) : Nat → GTree → Nat → Ren → Facts → GTree
  | 0, _, _, _, _ => .miss
  | f + 1, t, n, ν, K =>
    if t.due ν K then .pay K.owed (t.sift ver size A f n ν K.paid) else
    match t.wants ν K with
    | q :: l => if (q :: l).all (fun q => q.1.ok n && q.2.ok n) then
        .demand (q :: l) n fun n => let r := learnAll (l.length + 1) (q :: l) ν (K.at_ n); t.sift ver size A f n r.1 r.2
      else .miss
    | [] => match t.first ν K with
    | some (c, a, u) => if a.ok n then .br false c a (.k u) .miss (t.sift ver size A f n ν (K.side false c a (.k u) false)) else .miss
    | .none => match t with
      | .op (.alu w32 imm o a b) k => match ν.vl a, ν.vl b with
        | some a, some b => match K.σ.foldIn ver w32 imm o a b with
          | some x => k.sift ver size A f n (ν.push (some x)) K
          | .none => match K.narrow w32 o a b with
          | some x => k.sift ver size A f n (ν.push (some x)) K
          | .none => match K.done.find? fun q => q.1 = w32 && q.2.1 = imm && q.2.2.1 = o && q.2.2.2.1 = a && q.2.2.2.2.1 = b with
            | some q => k.sift ver size A f n (ν.push (some q.2.2.2.2.2)) K
            | .none =>
              let σ := if w32 && ver.explicitSignExt then { K.σ with n := K.σ.n + 1 } else K.σ.gain w32 o a b
              .op (.alu w32 imm o a b) (k.sift ver size A f (n + 1) (ν.push (some (.v n 0))) { K with σ, done := (w32, imm, o, a, b, .v n 0) :: K.done })
        | _, _ => .miss
      | .op (.endian e a) k => match ν.vl a with
        | some (.k c) => k.sift ver size A f n (ν.push (some (.k (evalEndian e c)))) K
        | some a => .op (.endian e a) (k.sift ver size A f (n + 1) (ν.push (some (.v n 0))) (K.at_ (n + 1)))
        | .none => .miss
      | .op (.load w a) k => match ν.vl a with
        | some a =>
          -- it is done, but not gone on from here before those beside it are done
          let load (w : MemWidth) (a : Vl) : GTree := if a.ok n then
              .op (.load w a) (t.sift ver size A f (n + 1) ν { K with σ := ({ K.σ with n := n + 1 }).bound (.v n 0) 0 (top w), loads := (w, a, .v n 0) :: K.loads }) else .miss
          if !K.free w a then .miss else match K.word w a with
          | some x => match t.beside K a ν with
            | some (w, b) => load w b
            | .none => k.sift ver size A f n (ν.push (some x)) K
          | .none => load w a
        | .none => .miss
      | .op (.store w a x) k => match ν.vl a, ν.vl x with
        | some a, some x => if !(a.ok n && x.ok n) then .miss else
          -- a store to a known place is not worth the wait
          if K.owed.isEmpty && a.fixed then .op (.store w a x) (k.sift ver size A f n ν (K.store w a))
          else k.sift ver size A f n ν { K with owed := K.owed ++ [(w, a, x)] }
        | _, _ => .miss
      | .br w32 c a b y m => match ν.vl a, ν.vl b with
        | some a, some b => match K.answer w32 c a b with
          | some true => y.sift ver size A f n ν K
          | some false => m.sift ver size A f n ν K
          | .none => .br w32 c a b (y.sift ver size A f n (ν.twin (twins w32 c a b true)) ((K.side w32 c a b true).twin (twins w32 c a b true)))
              (m.sift ver size A f n (ν.twin (twins w32 c a b false)) ((K.side w32 c a b false).twin (twins w32 c a b false)))
        | _, _ => .miss
      | .jump j args => match ν.all args.toList with
        | some l => if !K.owed.isEmpty then .miss else if l.length = size j then K.σ.prove l.toArray (A j) (.jump j l.toArray) else .miss
        | .none => .miss
      | .done r u => match ν.vl r, ν.vl u with
        | some r, some u => if !K.owed.isEmpty then .miss else .done r u
        | _, _ => .miss
      | .call h regs u j args => match ν.all regs.toList, ν.vl u, Ren.all ((ν.push (some (.v n 0))).push (some (.v (n + 1) 0))) args.toList with
        | some regs, some u, some l => if !K.owed.isEmpty then .miss else if l.length = size j ∧ (A j).all (fun b => (b.a.sub l.toArray).ok n) = true then K.σ.prove l.toArray (A j) (.call h regs.toArray u j l.toArray) else .miss
        | _, _, _ => .miss
      | .miss => .miss

/-- Parameters as they are. -/
def sameRen (n : Nat) : Ren := Array.ofFn (n := n) fun i => some (.v i.1 0)

/-- How many parameters a node has: the first has those of the start (`startSize`). -/
def sizes (n₀ : Nat) (size : Nat → Nat) (j : Nat) : Nat := if j = 0 then n₀ else size j

/-- The bounds of a node, but none for the first, and none that are not about its parameters. -/
def bounds (size : Nat → Nat) (A : Nat → List Bnd) (j : Nat) : List Bnd := if j = 0 then [] else (A j).filter fun b => b.a.ok (size j)

/-- `A`: bounds that are known at the nodes. -/
def Graph.sift (ver : Version) (n₀ : Nat) (size : Nat → Nat) (A : Nat → List Bnd) (G : Graph) : Graph :=
  let A' := (Array.range G.nodes.size).map (bounds size A)
  ⟨G.nodes.mapIdx fun j t => t.sift ver (sizes n₀ size) (fun i => A'.getD i []) (24 * t.size + 16) (sizes n₀ size j) (sameRen (sizes n₀ size j)) { σ := { KSt.blankSlate with n := sizes n₀ size j, bnds := A'.getD j [] } }⟩

/-! ## Why -/

/-- What is known holds. -/
structure Holds (ver : Version) (K : Facts) (ρ : Vals) (m : GuestMem) : Prop where
  n : K.σ.n = ρ.size
  bnds : ∀ b ∈ K.σ.bnds, BndIs ρ b
  done : ∀ q ∈ K.done, (q.2.2.2.1.ok ρ.size = true ∧ q.2.2.2.2.1.ok ρ.size = true ∧ q.2.2.2.2.2.ok ρ.size = true) ∧
    aluV ver q.1 q.2.1 q.2.2.1 (q.2.2.2.1.ev ρ) (q.2.2.2.2.1.ev ρ) = some (q.2.2.2.2.2.ev ρ)
  loads : ∀ q ∈ K.loads, (q.2.1.ok ρ.size = true ∧ q.2.2.ok ρ.size = true) ∧ m.load q.1 (q.2.1.ev ρ) = some (q.2.2.ev ρ)
  nots : ∀ q ∈ K.nots, (q.2.1.ok ρ.size = true ∧ q.2.2.ok ρ.size = true) ∧ evalJcc64 q.1 (q.2.1.ev ρ) (q.2.2.ev ρ) = false
  owed : ∀ q ∈ K.owed, q.2.1.ok ρ.size = true ∧ q.2.2.ok ρ.size = true

/-- The memory behind some stores. -/
def stores (ρ : Vals) : List (MemWidth × Vl × Vl) → GuestMem → Option GuestMem
  | [], m => some m
  | q :: l, m => (m.store q.1 (q.2.1.ev ρ) (q.2.2.ev ρ)).bind (stores ρ l)

section
variable {ver : Version} {size : Nat → Nat} {K : Facts} {ρ ρ' : Vals} {ν : Ren}

theorem bnds_push {σ : KSt} (h : ∀ b ∈ σ.bnds, BndIs ρ b) (z : UInt64) : ∀ b ∈ σ.bnds, BndIs (ρ.push z) b := fun b hb => (h b hb).push z

theorem bnds_gain {σ : KSt} (h : ∀ b ∈ σ.bnds, BndIs ρ b) (hn : σ.n = ρ.size) {w32 imm : Bool} {op : AluOp} {a b : Vl} (hx : w32 = false ∨ ver.explicitSignExt = false) {z : UInt64}
    (hz : aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = some z) : ∀ b' ∈ (σ.gain w32 op a b).bnds, BndIs (ρ.push z) b' := by
  unfold KSt.gain
  split
  · rename_i l u hr
    split
    rotate_left
    · exact bnds_push h z
    rename_i hu
    obtain ⟨g1, g2⟩ := reach_sound h hx hz hr
    have e : (Vl.v σ.n 0).ev (ρ.push z) = z := by rw [hn]; exact Vl.ev_new ρ z
    have := z.toNat_lt
    refine bnds_bound (σ := { σ with n := σ.n + 1 }) (bnds_push h z) (by simp [Vl.ok, hn]) ?_ ?_
    · rw [e, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]; exact g1
    · rw [e, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hu]; exact g2
  · exact bnds_push h z

theorem bnds_learn {σ : KSt} (h : ∀ b ∈ σ.bnds, BndIs ρ b) {i : Nat} {z : UInt64} (hz : ρ.getD i 0 = z) : ∀ b ∈ (σ.learn i z).bnds, BndIs ρ b := by
  intro b hb
  simp only [KSt.learn, List.mem_map] at hb
  obtain ⟨d, hd, rfl⟩ := hb
  have := h d hd
  exact ⟨Vl.ok_put this.a, by rw [Vl.ev_put hz]; exact this.lo, by rw [Vl.ev_put hz]; exact this.hi⟩

theorem bnds_side {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {w32 : Bool} {c : JmpCond} {x y : Vl} {yes : Bool} (hx : x.ok ρ.size = true) (hy : y.ok ρ.size = true)
    (h : jccV w32 c (x.ev ρ) (y.ev ρ) = yes) : ∀ b ∈ (σ.side w32 c x y yes).bnds, BndIs ρ b := by
  have eq : ∀ {x y : Vl}, x.ev ρ = y.ev ρ → ∀ b ∈ (σ.equal x y).bnds, BndIs ρ b := by
    intro x y h
    unfold KSt.equal
    split
    · refine bnds_learn hb ?_
      simp only [Vl.ev] at h
      rw [← h, UInt64.add_sub_cancel]
    · simp only [Vl.ev] at h
      split
      · rename_i hj; exact bnds_swap hb hj (swap_of h)
      split
      · rename_i hj; exact bnds_swap hb hj (swap_of h.symm)
      · exact hb
    · exact hb
  unfold KSt.side
  split
  · exact hb
  rename_i h32
  have h32 : w32 = false := by simpa using h32
  subst h32
  split <;> simp only [jccV, Bool.false_eq_true, ↓reduceIte, evalJcc64, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_eq_false_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, ne_eq] at h
  · exact eq h
  · exact eq h
  · exact bnds_under hb hx hy (UInt64.le_iff_toNat_le.mp h)
  · exact bnds_under hb hx hy (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h))
  · exact bnds_under hb hy hx (UInt64.le_iff_toNat_le.mp h)
  · exact bnds_under hb hy hx (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h))
  · exact bnds_under hb hx hy (UInt64.lt_iff_toNat_lt.mp h)
  · exact bnds_under hb hx hy (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h))
  · exact bnds_under hb hy hx (UInt64.lt_iff_toNat_lt.mp h)
  · exact bnds_under hb hy hx (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h))
  · split
    · exact bnds_signed hb hx h
    · exact hb
  · split
    · exact bnds_signed hb hx (Int64.not_lt.mp h)
    · exact hb
  · split
    · exact bnds_signed hb hx (Int64.le_of_lt h)
    · exact hb
  · split
    · exact bnds_signed hb hx (Int64.le_of_lt (Int64.not_le.mp h))
    · exact hb
  · split
    · exact bnds_unlike hb hx h
    · exact hb
  · split
    · exact bnds_unlike hb hx h
    · exact hb
  · exact hb

theorem less_sound {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a b : Vl} {d : Nat} (h : σ.less a b d = true) : (a.ev ρ).toNat + d ≤ (b.ev ρ).toNat := by
  unfold KSt.less at h
  split at h
  · rename_i l u l' u' hs hs'
    have g := span_sound hb hs; have g' := span_sound hb hs'
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · split at h
      · rw [decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        have := span_dist hb hs hs'
        omega
      · cases h
  · cases h

/-- **A question that is not asked** had this answer. -/
theorem answer_sound {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {w32 : Bool} {c : JmpCond} {a b : Vl} {r : Bool} (h : σ.answer w32 c a b = some r) : jccV w32 c (a.ev ρ) (b.ev ρ) = r := by
  unfold KSt.answer at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  rename_i h32
  have h32 : w32 = false := by simpa using h32
  subst h32
  split at h
  · rename_i hc; obtain ⟨rfl, rfl | rfl | rfl⟩ := hc <;> cases h <;> simp [jccV, evalJcc64]
  split at h
  · rename_i hc; obtain ⟨rfl, rfl | rfl | rfl⟩ := hc <;> cases h <;> simp [jccV, evalJcc64]
  have le : ∀ {a b : Vl} {d : Nat}, σ.less a b d = true → (a.ev ρ).toNat + d ≤ (b.ev ρ).toNat := less_sound hb
  split at h <;> first
    | (split at h
       · rename_i g
         cases h
         try rw [Bool.or_eq_true] at g
         try have g := le g
         try have g := g.imp le le
         simp only [jccV, evalJcc64, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_eq_false_iff_ne, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, gt_iff_lt, ge_iff_le]
         omega
       · first
         | cases h
         | (split at h
            · rename_i g
              have g := le g
              cases h
              simp only [jccV, evalJcc64, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, gt_iff_lt, ge_iff_le]
              omega
            · cases h))
    | cases h

theorem ask_sound {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {c : JmpCond} {a b : Vl} {k : GTree} {m : GuestMem} {res : Res} (h : gtree ver (σ.ask c a b k) ρ m = some res) :
    gtree ver k ρ m = some res ∧ evalJcc64 c (a.ev ρ) (b.ev ρ) = false := by
  unfold KSt.ask at h
  split at h
  · rename_i ha; exact ⟨h, by simpa [jccV] using answer_sound hb ha⟩
  · simp only [gtree, jccV, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hj; exact ⟨h, by simpa using hj⟩

theorem prove_sound {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {args : Array Vl} {k : GTree} {m : GuestMem} {res : Res} : ∀ {l : List Bnd}, gtree ver (σ.prove args l k) ρ m = some res →
    gtree ver k ρ m = some res ∧ ∀ b ∈ l, b.lo ≤ (b.a.sub args).ev ρ ∧ (b.a.sub args).ev ρ ≤ b.hi
  | [], h => ⟨h, fun b hb => by cases hb⟩
  | b :: l, h => by
    obtain ⟨h, g1⟩ := ask_sound hb h
    obtain ⟨h, g2⟩ := ask_sound hb h
    obtain ⟨h, g⟩ := prove_sound hb h
    refine ⟨h, fun b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · simp only [evalJcc64, decide_eq_false_iff_not] at g1 g2
      exact ⟨UInt64.not_lt.mp g1, UInt64.not_lt.mp g2⟩
    · exact g b' hb'

theorem Holds.learn {m : GuestMem} (h : Holds ver K ρ m) {i : Nat} {z : UInt64} (hz : ρ.getD i 0 = z) : Holds ver (K.learn i z) ρ m where
  n := h.n
  bnds := bnds_learn h.bnds hz
  done := by
    intro q hq
    simp only [Facts.learn, List.mem_map] at hq
    obtain ⟨d, hd, rfl⟩ := hq
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h.done d hd
    exact ⟨⟨Vl.ok_put h1, Vl.ok_put h2, Vl.ok_put h3⟩, by rw [Vl.ev_put hz, Vl.ev_put hz, Vl.ev_put hz]; exact h4⟩
  loads := by
    intro q hq
    simp only [Facts.learn, List.mem_map] at hq
    obtain ⟨d, hd, rfl⟩ := hq
    obtain ⟨⟨h1, h2⟩, h4⟩ := h.loads d hd
    exact ⟨⟨Vl.ok_put h1, Vl.ok_put h2⟩, by rw [Vl.ev_put hz, Vl.ev_put hz]; exact h4⟩
  nots := by
    intro q hq
    simp only [Facts.learn, List.mem_map] at hq
    obtain ⟨d, hd, rfl⟩ := hq
    obtain ⟨⟨h1, h2⟩, h4⟩ := h.nots d hd
    exact ⟨⟨Vl.ok_put h1, Vl.ok_put h2⟩, by rw [Vl.ev_put hz, Vl.ev_put hz]; exact h4⟩
  owed := by
    intro q hq
    simp only [Facts.learn, List.mem_map] at hq
    obtain ⟨d, hd, rfl⟩ := hq
    exact ⟨Vl.ok_put (h.owed d hd).1, Vl.ok_put (h.owed d hd).2⟩

theorem stores_put {i : Nat} {z : UInt64} (hz : ρ.getD i 0 = z) : ∀ (l : List (MemWidth × Vl × Vl)) (m : GuestMem), stores ρ (l.map fun q => (q.1, q.2.1.put i z, q.2.2.put i z)) m = stores ρ l m
  | [], _ => rfl
  | q :: l, m => by
    simp only [List.map_cons, stores, Vl.ev_put hz]
    exact congrArg _ (funext fun m' => stores_put hz l m')

theorem stores_grow (g : Grows ρ ρ') : ∀ (l : List (MemWidth × Vl × Vl)) (m : GuestMem), (∀ q ∈ l, q.2.1.ok ρ.size = true ∧ q.2.2.ok ρ.size = true) → stores ρ' l m = stores ρ l m
  | [], _, _ => rfl
  | q :: l, m, h => by
    have u := h q List.mem_cons_self
    simp only [stores, (g _ u.1).2, (g _ u.2).2]
    exact congrArg _ (funext fun m' => stores_grow g l m' fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem stores_last (q : MemWidth × Vl × Vl) : ∀ (l : List (MemWidth × Vl × Vl)) (m : GuestMem), stores ρ (l ++ [q]) m = (stores ρ l m).bind fun m' => m'.store q.1 (q.2.1.ev ρ) (q.2.2.ev ρ)
  | [], m => by simp [stores]
  | p :: l, m => by
    simp only [List.cons_append, stores, Option.bind_assoc]
    exact congrArg _ (funext fun m' => stores_last q l m')

/-- A load beside all these stores. -/
theorem stores_load {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {w : MemWidth} {a : Vl} : ∀ {l : List (MemWidth × Vl × Vl)} {m m' : GuestMem}, (l.all fun q => σ.apart a w.bytes.toNat q.2.1 q.1.bytes.toNat) = true →
    stores ρ l m = some m' → m'.load w (a.ev ρ) = m.load w (a.ev ρ)
  | [], m, m', _, h => by cases h; rfl
  | q :: l, m, m', ha, h => by
    simp only [stores, Option.bind_eq_some_iff] at h
    obtain ⟨m₁, h1, h2⟩ := h
    rw [List.all_cons, Bool.and_eq_true] at ha
    rw [stores_load hb ha.2 h2, load_after_apart h1 (apart_sound hb ha.1)]

theorem pay_sound {k : GTree} {res : Res} : ∀ {l : List (MemWidth × Vl × Vl)} {m : GuestMem}, gtree ver (.pay l k) ρ m = some res → ∃ m', stores ρ l m = some m' ∧ gtree ver k ρ m' = some res
  | [], m, h => ⟨m, rfl, h⟩
  | q :: l, m, h => by
    simp only [GTree.pay, List.foldr_cons, gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨m₁, h1, rfl⟩, h⟩ := h
    obtain ⟨m', h2, h3⟩ := pay_sound (l := l) h
    exact ⟨m', by simp only [stores, h1, Option.bind_some]; exact h2, h3⟩

/-- With more variables all of it holds still. -/
theorem Holds.grow {m : GuestMem} (h : Holds ver K ρ m) (g : Grows ρ ρ') {n : Nat} (hn : n = ρ'.size) : Holds ver (K.at_ n) ρ' m where
  n := hn
  bnds := fun b hb => let q := h.bnds b hb; let u := g b.a q.a; ⟨u.1, by rw [u.2]; exact q.lo, by rw [u.2]; exact q.hi⟩
  done := by
    intro q hq
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h.done q hq
    exact ⟨⟨(g _ h1).1, (g _ h2).1, (g _ h3).1⟩, by rw [(g _ h1).2, (g _ h2).2, (g _ h3).2]; exact h4⟩
  loads := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h4⟩ := h.loads q hq
    exact ⟨⟨(g _ h1).1, (g _ h2).1⟩, by rw [(g _ h1).2, (g _ h2).2]; exact h4⟩
  nots := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h4⟩ := h.nots q hq
    exact ⟨⟨(g _ h1).1, (g _ h2).1⟩, by rw [(g _ h1).2, (g _ h2).2]; exact h4⟩
  owed := fun q hq => ⟨(g _ (h.owed q hq).1).1, (g _ (h.owed q hq).2).1⟩

theorem Holds.side {m : GuestMem} (h : Holds ver K ρ m) {w32 : Bool} {c : JmpCond} {x y : Vl} {yes : Bool} (hx : x.ok ρ.size = true) (hy : y.ok ρ.size = true)
    (e : jccV w32 c (x.ev ρ) (y.ev ρ) = yes) : Holds ver (K.side w32 c x y yes) ρ m where
  n := by rw [← h.n]; exact side_n ..
  bnds := bnds_side h.bnds hx hy e
  done := h.done
  loads := h.loads
  owed := h.owed
  nots := by
    intro q hq
    unfold Facts.side at hq
    dsimp only at hq
    split at hq
    · split at hq
      · exact h.nots q hq
      rename_i h32
      have h32 : w32 = false := by simpa using h32
      subst h32
      split at hq
      · rename_i hy'
        split at hq
        · rename_i d hd
          rcases List.mem_cons.mp hq with rfl | hq
          · refine ⟨⟨hx, hy⟩, ?_⟩
            subst hy'
            have e : evalJcc64 c _ _ = true := e
            show evalJcc64 d _ _ = false
            rw [neg_jcc hd, e]; rfl
          · exact h.nots q hq
        · exact h.nots q hq
      · rename_i hy'
        have hy' : yes = false := by simpa using hy'
        subst hy'
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨⟨hx, hy⟩, e⟩
        · exact h.nots q hq
    · exact h.nots q hq

theorem Holds.store {m m' : GuestMem} (h : Holds ver K ρ m) {w : MemWidth} {a : Vl} {x : UInt64} (hs : m.store w (a.ev ρ) x = some m') : Holds ver (K.store w a) ρ m' where
  n := h.n
  bnds := h.bnds
  done := h.done
  loads := by
    intro q hq
    simp only [Facts.store, List.mem_filter] at hq
    obtain ⟨hq, ha⟩ := hq
    obtain ⟨g, h4⟩ := h.loads q hq
    exact ⟨g, by rw [load_after_apart hs (apart_sound h.bnds ha)]; exact h4⟩
  nots := h.nots
  owed := h.owed

theorem Holds.paid {m m' : GuestMem} (h : Holds ver K ρ m) (hs : stores ρ K.owed m = some m') : Holds ver K.paid ρ m' := by
  have key : ∀ (l : List (MemWidth × Vl × Vl)) (K : Facts) (m : GuestMem), Holds ver K ρ m → stores ρ l m = some m' → Holds ver (l.foldl (fun K q => K.store q.1 q.2.1) K) ρ m' := by
    intro l; induction l with
    | nil => intro K m h hs; cases hs; exact h
    | cons q l ih =>
      intro K m h hs
      simp only [stores, Option.bind_eq_some_iff] at hs
      obtain ⟨m₁, h1, h2⟩ := hs
      exact ih _ m₁ (h.store h1) h2
  exact { key K.owed K m h hs with owed := fun q hq => by cases hq }

/-- **A question that is not asked** had this answer. -/
theorem known_sound {m : GuestMem} (h : Holds ver K ρ m) {w32 : Bool} {c : JmpCond} {a b : Vl} {r : Bool} (e : K.answer w32 c a b = some r) : jccV w32 c (a.ev ρ) (b.ev ρ) = r := by
  unfold Facts.answer at e
  split at e
  · rename_i hq; cases e; exact answer_sound h.bnds hq
  split at e
  · cases e
  rename_i h32
  have h32 : w32 = false := by simpa using h32
  subst h32
  obtain ⟨q, hq, e⟩ := List.exists_of_findSome?_eq_some e
  rw [Option.map_eq_some_iff] at e
  obtain ⟨s, hs, rfl⟩ := e
  have := asks_sound hs ρ
  rw [(h.nots q hq).2] at this
  show evalJcc64 c _ _ = _
  rw [this]; cases s <;> rfl

theorem word_sound {m : GuestMem} (h : Holds ver K ρ m) {w : MemWidth} {a x : Vl} (e : K.word w a = some x) : x.ok ρ.size = true ∧ m.load w (a.ev ρ) = some (x.ev ρ) := by
  unfold Facts.word at e
  rw [Option.map_eq_some_iff] at e
  obtain ⟨q, hq, rfl⟩ := e
  have hm := List.mem_of_find?_eq_some hq
  have hp := List.find?_some hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨-, g1⟩, g2⟩ := h.loads q hm
  rw [hp.1, hp.2] at g2
  exact ⟨g1, g2⟩

theorem RenIs.grow (h : RenIs ν ρ ρ') {ρ'' : Vals} (g : Grows ρ' ρ'') : RenIs ν ρ ρ'' where
  size := h.size
  is := fun i x e => let u := h.is i x e; let v := g x u.1; ⟨v.1, by rw [v.2]; exact u.2⟩

/-! ### Equalities -/

theorem differ_sound {q : Vl × Vl} {n : Nat} {k : Vl → Nat → GTree} {m : GuestMem} {res : Res} (h1 : q.1.ok ρ.size = true) (hn : n = ρ.size)
    (h : gtree ver (.differ q n k) ρ m = some res) :
    ∃ ρ' x, Grows ρ ρ' ∧ x.ok ρ'.size = true ∧ (x.ev ρ' = 0 → q.1.ev ρ = q.2.ev ρ) ∧ gtree ver (k x ρ'.size) ρ' m = some res := by
  unfold GTree.differ at h
  split at h
  · rename_i hz
    exact ⟨ρ, q.1, .refl ρ, h1, fun e => by rw [e, hz]; rfl, by rw [← hn]; exact h⟩
  · have e : aluV ver false false .xor (q.1.ev ρ) (q.2.ev ρ) = some (q.1.ev ρ ^^^ q.2.ev ρ) := by simp [aluV, evalAlu64]
    simp only [gtree, gop, e, Option.map_some, Option.bind_some] at h
    refine ⟨ρ.push (q.1.ev ρ ^^^ q.2.ev ρ), .v n 0, .push ρ _, by simp [Vl.ok, hn], fun e => ?_, by simpa [hn] using h⟩
    rw [hn, Vl.ev_new] at e
    exact UInt64.xor_eq_zero_iff.mp e

theorem zeros_sound {k : Nat → GTree} {m : GuestMem} {res : Res} : ∀ {l : List (Vl × Vl)} {acc : Vl} {n : Nat} {ρ : Vals}, acc.ok ρ.size = true → (∀ q ∈ l, q.1.ok ρ.size = true ∧ q.2.ok ρ.size = true) →
    n = ρ.size → gtree ver (.zeros k acc l n) ρ m = some res → ∃ ρ', Grows ρ ρ' ∧ gtree ver (k ρ'.size) ρ' m = some res ∧ acc.ev ρ = 0 ∧ ∀ q ∈ l, q.1.ev ρ = q.2.ev ρ
  | [], acc, n, ρ, ha, _, hn, h => by
    simp only [GTree.zeros, gtree] at h
    split at h
    · cases h
    · rename_i hj
      exact ⟨ρ, .refl ρ, by rw [← hn]; exact h, by simpa [jccV, evalJcc64, Vl.ev] using hj, fun q hq => by cases hq⟩
  | q :: l, acc, n, ρ, ha, hl, hn, h => by
    unfold GTree.zeros at h
    have o1 := (hl q List.mem_cons_self).1
    obtain ⟨ρ₁, x, g1, hx, hd, h⟩ := differ_sound o1 hn h
    have e : aluV ver false false .or (acc.ev ρ₁) (x.ev ρ₁) = some (acc.ev ρ₁ ||| x.ev ρ₁) := by simp [aluV, evalAlu64]
    simp only [gtree, gop, e, Option.map_some, Option.bind_some] at h
    have g2 := g1.trans (.push ρ₁ (acc.ev ρ₁ ||| x.ev ρ₁))
    obtain ⟨ρ₂, g3, h, hz, hr⟩ := zeros_sound (l := l) (by simp [Vl.ok]) (fun q hq => let u := hl q (List.mem_cons_of_mem _ hq); ⟨(g2 _ u.1).1, (g2 _ u.2).1⟩) (by simp) h
    rw [Vl.ev_new] at hz
    obtain ⟨z1, z2⟩ := UInt64.or_eq_zero_iff.mp hz
    refine ⟨ρ₂, g2.trans g3, h, by rw [← (g1 _ ha).2]; exact z1, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hd z2
    · have u := hl q' (List.mem_cons_of_mem _ hq')
      have := hr q' hq'
      rw [(g2 _ u.1).2, (g2 _ u.2).2] at this; exact this

theorem demand_sound {k : Nat → GTree} {m : GuestMem} {res : Res} {l : List (Vl × Vl)} {n : Nat} (hl : ∀ q ∈ l, q.1.ok ρ.size = true ∧ q.2.ok ρ.size = true) (hn : n = ρ.size)
    (h : gtree ver (.demand l n k) ρ m = some res) : ∃ ρ', Grows ρ ρ' ∧ gtree ver (k ρ'.size) ρ' m = some res ∧ ∀ q ∈ l, q.1.ev ρ = q.2.ev ρ := by
  unfold GTree.demand at h
  split at h
  · exact ⟨ρ, .refl ρ, by rw [← hn]; exact h, fun q hq => by cases hq⟩
  · simp only [gtree] at h
    split at h
    · cases h
    · rename_i q hj
      refine ⟨ρ, .refl ρ, by rw [← hn]; exact h, fun q' hq => ?_⟩
      rw [List.mem_singleton] at hq; subst hq
      simpa [jccV, evalJcc64] using hj
  · rename_i q l _
    have o1 := (hl q List.mem_cons_self).1
    obtain ⟨ρ₁, x, g1, hx, hd, h⟩ := differ_sound o1 hn h
    obtain ⟨ρ₂, g2, h, hz, hr⟩ := zeros_sound hx (fun q hq => let u := hl q (List.mem_cons_of_mem _ hq); ⟨(g1 _ u.1).1, (g1 _ u.2).1⟩) rfl h
    refine ⟨ρ₂, g1.trans g2, h, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hd hz
    · have u := hl q' (List.mem_cons_of_mem _ hq')
      have := hr q' hq'
      rw [(g1 _ u.1).2, (g1 _ u.2).2] at this; exact this

theorem RenIs.learn (h : RenIs ν ρ ρ') {i : Nat} {z : UInt64} (hz : ρ'.getD i 0 = z) : RenIs (ν.learn i z) ρ ρ' where
  size := by simp [Ren.learn, h.size]
  is := by
    intro j x e
    have e : (ν.getD j none).map (.put i z) = some x := by
      rw [← e]; simp only [Ren.learn, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases ν[j]? <;> rfl
    rw [Option.map_eq_some_iff] at e
    obtain ⟨y, hy, rfl⟩ := e
    obtain ⟨h1, h2⟩ := h.is j y hy
    exact ⟨Vl.ok_put h1, by rw [Vl.ev_put hz, h2]⟩

/-- What `twins` says is so. -/
def Twins (ρ : Vals) (s : Option (Nat × Nat × UInt64)) : Prop := ∀ i j z, s = some (i, j, z) → j < i ∧ ρ.getD i 0 = ρ.getD j 0 + z

theorem twins_sound {w32 : Bool} {c : JmpCond} {a b : Vl} {yes : Bool} (e : jccV w32 c (a.ev ρ) (b.ev ρ) = yes) : Twins ρ (twins w32 c a b yes) := by
  intro i j z h
  unfold twins at h
  split at h
  · rename_i hc
    obtain ⟨rfl, hc⟩ := hc
    have e : a.ev ρ = b.ev ρ := by
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [jccV, evalJcc64] using e
    split at h
    · simp only [Vl.ev] at e
      split at h
      · rename_i hj; cases h; exact ⟨hj, swap_of e⟩
      split at h
      · rename_i hj; cases h; exact ⟨hj, swap_of e.symm⟩
      · cases h
    · cases h
  · cases h

theorem Vl.ok_twin {s : Option (Nat × Nat × UInt64)} (hs : Twins ρ s) {n : Nat} {x : Vl} (h : x.ok n = true) : (x.twin s).ok n = true := by
  unfold Vl.twin
  split
  · exact Vl.ok_swap (hs _ _ _ rfl).1 h
  · exact h

theorem Vl.ev_twin {s : Option (Nat × Nat × UInt64)} (hs : Twins ρ s) (x : Vl) : (x.twin s).ev ρ = x.ev ρ := by
  unfold Vl.twin
  split
  · exact Vl.ev_swap (hs _ _ _ rfl).2 x
  · rfl

theorem Holds.twin {m : GuestMem} (h : Holds ver K ρ m) {s : Option (Nat × Nat × UInt64)} (hs : Twins ρ s) : Holds ver (K.twin s) ρ m := by
  unfold Facts.twin
  split
  rotate_left
  · exact h
  rename_i i j z
  obtain ⟨hj, hz⟩ := hs i j z rfl
  refine ⟨h.n, bnds_swap h.bnds hj hz, ?_, ?_, ?_, ?_⟩ <;>
    (intro q hq; simp only [List.mem_map] at hq; obtain ⟨d, hd, rfl⟩ := hq)
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h.done d hd
    exact ⟨⟨Vl.ok_swap hj h1, Vl.ok_swap hj h2, Vl.ok_swap hj h3⟩, by rw [Vl.ev_swap hz, Vl.ev_swap hz, Vl.ev_swap hz]; exact h4⟩
  · obtain ⟨⟨h1, h2⟩, h4⟩ := h.loads d hd
    exact ⟨⟨Vl.ok_swap hj h1, Vl.ok_swap hj h2⟩, by rw [Vl.ev_swap hz, Vl.ev_swap hz]; exact h4⟩
  · obtain ⟨⟨h1, h2⟩, h4⟩ := h.nots d hd
    exact ⟨⟨Vl.ok_swap hj h1, Vl.ok_swap hj h2⟩, by rw [Vl.ev_swap hz, Vl.ev_swap hz]; exact h4⟩
  · exact ⟨Vl.ok_swap hj (h.owed d hd).1, Vl.ok_swap hj (h.owed d hd).2⟩

theorem stores_twin {s : Option (Nat × Nat × UInt64)} (hs : Twins ρ s) (K : Facts) (m : GuestMem) : stores ρ (K.twin s).owed m = stores ρ K.owed m := by
  unfold Facts.twin
  split
  rotate_left
  · rfl
  rename_i i j z
  have hz := (hs i j z rfl).2
  show stores ρ (K.owed.map _) m = _
  generalize K.owed = l
  induction l generalizing m with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, stores, Vl.ev_swap hz]
    cases m.store q.1 (q.2.1.ev ρ) (q.2.2.ev ρ) with
    | none => rfl
    | some m' => exact ih m'

theorem RenIs.twin (h : RenIs ν ρ ρ') {s : Option (Nat × Nat × UInt64)} (hs : Twins ρ' s) : RenIs (ν.twin s) ρ ρ' := by
  unfold Ren.twin
  split
  rotate_left
  · exact h
  rename_i i j z
  obtain ⟨hj, hz⟩ := hs i j z rfl
  refine ⟨by simp [h.size], fun k x e => ?_⟩
  have e : (ν.getD k none).map (.swap i j z) = some x := by
    rw [← e]; simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases ν[k]? <;> rfl
  rw [Option.map_eq_some_iff] at e
  obtain ⟨y, hy, rfl⟩ := e
  obtain ⟨h1, h2⟩ := h.is k y hy
  exact ⟨Vl.ok_swap hj h1, by rw [Vl.ev_swap hz, h2]⟩

theorem learnAll_owed {m : GuestMem} : ∀ (f : Nat) (l : List (Vl × Vl)) (ν : Ren) (K : Facts), (∀ q ∈ l, q.1.ev ρ' = q.2.ev ρ') → stores ρ' (learnAll f l ν K).2.owed m = stores ρ' K.owed m
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | f + 1, (a, b) :: l, ν, K, hl => by
    have e := hl (a, b) List.mem_cons_self
    unfold learnAll
    split
    · rename_i i c y
      have hz : ρ'.getD i 0 = y - c := by
        simp only [Vl.ev] at e
        rw [← e, UInt64.add_sub_cancel]
      rw [learnAll_owed f _ _ _ fun q hq => ?_]
      · exact stores_put hz K.owed m
      · simp only [List.mem_map] at hq
        obtain ⟨d, hd, rfl⟩ := hq
        rw [Vl.ev_put hz, Vl.ev_put hz]; exact hl d (List.mem_cons_of_mem _ hd)
    · have hs := twins_sound (ρ := ρ') (w32 := false) (c := .eq) (yes := true) (by simpa [jccV, evalJcc64] using e)
      dsimp only
      rw [learnAll_owed f _ _ _ fun q hq => ?_]
      · exact stores_twin hs _ m
      · simp only [List.mem_map] at hq
        obtain ⟨d, hd, rfl⟩ := hq
        rw [Vl.ev_twin hs, Vl.ev_twin hs]; exact hl d (List.mem_cons_of_mem _ hd)

theorem learnAll_sound {m : GuestMem} : ∀ (f : Nat) (l : List (Vl × Vl)) (ν : Ren) (K : Facts), RenIs ν ρ ρ' → Holds ver K ρ' m →
    (∀ q ∈ l, (q.1.ok ρ'.size = true ∧ q.2.ok ρ'.size = true) ∧ q.1.ev ρ' = q.2.ev ρ') → RenIs (learnAll f l ν K).1 ρ ρ' ∧ Holds ver (learnAll f l ν K).2 ρ' m
  | 0, _, _, _, h, hK, _ => ⟨h, hK⟩
  | _ + 1, [], _, _, h, hK, _ => ⟨h, hK⟩
  | f + 1, (a, b) :: l, ν, K, h, hK, hl => by
    obtain ⟨⟨o1, o2⟩, e⟩ := hl (a, b) List.mem_cons_self
    unfold learnAll
    split
    · rename_i i c y
      have hz : ρ'.getD i 0 = y - c := by
        simp only [Vl.ev] at e
        rw [← e, UInt64.add_sub_cancel]
      refine learnAll_sound f _ _ _ (h.learn hz) (hK.learn hz) fun q hq => ?_
      simp only [List.mem_map] at hq
      obtain ⟨d, hd, rfl⟩ := hq
      obtain ⟨⟨u1, u2⟩, u3⟩ := hl d (List.mem_cons_of_mem _ hd)
      exact ⟨⟨Vl.ok_put u1, Vl.ok_put u2⟩, by rw [Vl.ev_put hz, Vl.ev_put hz]; exact u3⟩
    · have hs := twins_sound (ρ := ρ') (w32 := false) (c := .eq) (yes := true) (by simpa [jccV, evalJcc64] using e)
      have hn' : ∀ q ∈ (JmpCond.ne, a, b) :: K.nots, (q.2.1.ok ρ'.size = true ∧ q.2.2.ok ρ'.size = true) ∧ evalJcc64 q.1 (q.2.1.ev ρ') (q.2.2.ev ρ') = false := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨⟨o1, o2⟩, by simpa [evalJcc64] using e⟩
        · exact hK.nots q hq
      have hK₁ : Holds ver { K with nots := (.ne, a, b) :: K.nots } ρ' m := { hK with nots := hn' }
      refine learnAll_sound f _ _ _ (h.twin hs) (hK₁.twin hs) fun q hq => ?_
      simp only [List.mem_map] at hq
      obtain ⟨d, hd, rfl⟩ := hq
      obtain ⟨⟨u1, u2⟩, u3⟩ := hl d (List.mem_cons_of_mem _ hd)
      exact ⟨⟨Vl.ok_twin hs u1, Vl.ok_twin hs u2⟩, by rw [Vl.ev_twin hs, Vl.ev_twin hs]; exact u3⟩

theorem RenIs.known (h : RenIs ν ρ ρ') {x : Vl} {z : UInt64} (h1 : x.ok ρ'.size = true) (h2 : x.ev ρ' = z) : RenIs (ν.push (some x)) (ρ.push z) ρ' where
  size := by simp [h.size]
  is := by
    intro i y e
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at e ⊢
    split at e
    · rename_i hi
      cases e
      rw [ite_eq_left (by rw [← h.size]; exact hi)]
      exact ⟨h1, h2⟩
    · rename_i hi
      rw [ite_eq_right (by rw [← h.size]; exact hi)]
      simpa [Array.getD_eq_getD_getElem?] using h.is i y (by simpa [Array.getD_eq_getD_getElem?] using e)

theorem up_down {x : UInt64} (h : x.toNat < 2 ^ 32) : (x <<< (32 &&& 63)) >>> (32 &&& 63) = x := by
  apply UInt64.toNat_inj.mp
  rw [show (32 &&& 63 : UInt64) = 32 from rfl, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem up_down_signed {x : UInt64} (h : x.toNat < 2 ^ 31) : arsh64 (x <<< (32 &&& 63)) 32 = x := by
  have e : (x <<< (32 &&& 63)).toNat = x.toNat * 2 ^ 32 := by
    rw [show (32 &&& 63 : UInt64) = 32 from rfl, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have top : (x <<< (32 &&& 63)) &&& 0x8000000000000000 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit]
    by_cases hi : 63 = i
    · subst hi; rw [Nat.testBit_lt_two_pow (by rw [e]; omega), Bool.false_and]
    · simp [hi]
  have back := up_down (x := x) (by omega)
  generalize x <<< (32 &&& 63) = y at top back ⊢
  unfold arsh64
  dsimp only
  rw [top]
  exact back

theorem narrow_sound {ver : Version} {K : Facts} {ρ : Vals} {m : GuestMem} (h : Holds ver K ρ m) {w32 imm : Bool} {o : AluOp} {a b x : Vl} (e : K.narrow w32 o a b = some x) :
    x.ok ρ.size = true ∧ aluV ver w32 imm o (a.ev ρ) (b.ev ρ) = some (x.ev ρ) := by
  unfold Facts.narrow at e
  split at e
  rotate_left
  · cases e
  rename_i hc
  obtain ⟨rfl, rfl, ho⟩ := hc
  rw [Option.bind_eq_some_iff] at e
  obtain ⟨q, hq, e⟩ := e
  rw [Option.bind_eq_some_iff] at e
  obtain ⟨s, hs, e⟩ := e
  split at e
  rotate_left
  · cases e
  rename_i hlt
  cases e
  have hp := List.find?_some hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := hp
  obtain ⟨⟨g1, -, -⟩, g2⟩ := h.done q (List.mem_of_find?_eq_some hq)
  have hb := (span_sound h.bnds hs).2
  rw [p1, p2, p3, p4] at g2
  simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Vl.ev.eq_1, Option.some.injEq] at g2
  refine ⟨g1, ?_⟩
  rcases ho with rfl | rfl <;> simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Vl.ev.eq_1, Option.some.injEq] <;> rw [← g2]
  · exact up_down (by omega)
  · refine up_down_signed ?_
    rcases hlt with hlt | ⟨hlt, -⟩
    · omega
    · cases hlt

/-- Values that node `j` may start with. -/
def Fine (size : Nat → Nat) (A : Nat → List Bnd) (j : Nat) (ρ : Vals) : Prop := ρ.size = size j ∧ ∀ b ∈ A j, BndIs ρ b

/-- The same end. -/
inductive Alike (size : Nat → Nat) (A : Nat → List Bnd) : Res → Res → Prop
  | jump {j ρ m} : Fine size A j ρ → Alike size A (.jump j ρ m) (.jump j ρ m)
  | done {r u m} : Alike size A (.done r u m) (.done r u m)
  | call {h regs u j args args' ρ ρ' m} : (∀ y z, args.map (·.ev ((ρ.push y).push z)) = args'.map (·.ev ((ρ'.push y).push z)) ∧ Fine size A j (args.map (·.ev ((ρ.push y).push z)))) →
      Alike size A (.call h regs u j args ρ m) (.call h regs u j args' ρ' m)

theorem all_length : ∀ {l l' : List Vl}, ν.all l = some l' → l'.length = l.length
  | [], l', e => by cases e; rfl
  | x :: l, l', e => by
    simp only [Ren.all, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, hy, ys, hys, rfl⟩ := e
    simp [all_length (l := l) hys]

theorem all_array (h : RenIs ν ρ ρ') {args : Array Vl} {l : List Vl} (e : ν.all args.toList = some l) : l.toArray.map (·.ev ρ') = args.map (·.ev ρ) ∧ args.size = l.length := by
  refine ⟨?_, by rw [all_length e]; simp⟩
  rw [List.map_toArray, h.all e, ← Array.toList_map, Array.toArray_toList]

/-- One tree: the old one gives the same end, on the memory with the stores that are owed. -/
theorem sift_tree {A : Nat → List Bnd} (hA : ∀ j, ∀ b ∈ A j, b.a.ok (size j) = true) : ∀ (f : Nat) (t : GTree) (n : Nat) (ν : Ren) (K : Facts) (ρ ρ' : Vals) (m : GuestMem) (res' : Res), RenIs ν ρ ρ' → Holds ver K ρ' m → n = ρ'.size →
    gtree ver (t.sift ver size A f n ν K) ρ' m = some res' → ∃ m', stores ρ' K.owed m = some m' ∧ ∃ res, gtree ver t ρ m' = some res ∧ Alike size A res res' := by
  intro f
  induction f with
  | zero => intro t n ν K ρ ρ' m res' _ _ _ e; cases e
  | succ f ih =>
    intro t n ν K ρ ρ' m res' h hK hn e
    unfold GTree.sift at e
    split at e
    · -- the stores
      obtain ⟨m', hs, e⟩ := pay_sound e
      obtain ⟨m₂, h2, r⟩ := ih t n ν K.paid ρ ρ' m' res' h (hK.paid hs) hn e
      cases h2
      exact ⟨m', hs, r⟩
    split at e
    · -- first the equalities
      rename_i q l _
      split at e
      rotate_left
      · cases e
      rename_i ho
      rw [List.all_eq_true] at ho
      have ho : ∀ q' ∈ q :: l, q'.1.ok ρ'.size = true ∧ q'.2.ok ρ'.size = true := fun q' hq => by have := ho q' hq; rw [Bool.and_eq_true, hn] at this; exact this
      obtain ⟨ρ₁, g, e, hq⟩ := demand_sound ho hn e
      obtain ⟨a1, a2⟩ := learnAll_sound (l.length + 1) (q :: l) ν (K.at_ ρ₁.size) (h.grow g) (hK.grow g rfl)
        fun q' hq' => ⟨⟨(g _ (ho q' hq').1).1, (g _ (ho q' hq').2).1⟩, by rw [(g _ (ho q' hq').1).2, (g _ (ho q' hq').2).2]; exact hq q' hq'⟩
      obtain ⟨m', hs, r⟩ := ih t _ _ _ ρ ρ₁ m res' a1 a2 rfl e
      refine ⟨m', ?_, r⟩
      rw [learnAll_owed _ _ _ _ fun q' hq' => by rw [(g _ (ho q' hq').1).2, (g _ (ho q' hq').2).2]; exact hq q' hq'] at hs
      rw [← stores_grow g K.owed m hK.owed]; exact hs
    split at e
    · -- first the narrowest bound
      rename_i c a u _
      split at e
      rotate_left
      · cases e
      rename_i ha
      have ha : a.ok ρ'.size = true := by rw [← hn]; exact ha
      simp only [gtree] at e
      split at e
      · cases e
      · rename_i hj
        have := ih t n ν _ ρ ρ' m res' h (hK.side (y := .k u) ha rfl (by simpa using hj)) hn e
        exact this
    split at e
    · -- arithmetic
      rename_i w32 imm op a b k _ _ _
      split at e
      · rename_i a' b' ha hb
        have oa := h.vl ha; have ob := h.vl hb
        split at e
        · rename_i x hx
          obtain ⟨g1, g2⟩ := foldIn_sound hK.bnds hx oa.1 ob.1
          rw [oa.2, ob.2] at g2
          obtain ⟨m', hs, res, r1, r2⟩ := ih k n _ K (ρ.push (x.ev ρ')) ρ' m res' (h.known g1 rfl) hK hn e
          exact ⟨m', hs, res, by simp only [gtree, gop, g2, Option.map_some, Option.bind_some]; exact r1, r2⟩
        split at e
        · rename_i x hx
          obtain ⟨g1, g2⟩ := narrow_sound (imm := imm) hK hx
          rw [oa.2, ob.2] at g2
          obtain ⟨m', hs, res, r1, r2⟩ := ih k n _ K (ρ.push (x.ev ρ')) ρ' m res' (h.known g1 rfl) hK hn e
          exact ⟨m', hs, res, by simp only [gtree, gop, g2, Option.map_some, Option.bind_some]; exact r1, r2⟩
        split at e
        · rename_i q hq
          have hm := List.mem_of_find?_eq_some hq
          have hp := List.find?_some hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
          obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hp
          obtain ⟨⟨-, -, g1⟩, g2⟩ := hK.done q hm
          rw [p1, p2, p3, p4, p5, oa.2, ob.2] at g2
          obtain ⟨m', hs, res, r1, r2⟩ := ih k n _ K (ρ.push (q.2.2.2.2.2.ev ρ')) ρ' m res' (h.known g1 rfl) hK hn e
          exact ⟨m', hs, res, by simp only [gtree, gop, g2, Option.map_some, Option.bind_some]; exact r1, r2⟩
        · simp only [gtree, gop, oa.2, ob.2, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
          obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := e
          have hz' : aluV ver w32 imm op (a'.ev ρ') (b'.ev ρ') = some z := by rw [oa.2, ob.2]; exact hz
          have hK₀ := hK.grow (.push ρ' z) rfl
          have hK' : Holds ver { K with σ := if (w32 && ver.explicitSignExt) = true then { K.σ with n := K.σ.n + 1 } else K.σ.gain w32 op a' b', done := (w32, imm, op, a', b', .v n 0) :: K.done } (ρ'.push z) m := by
            refine ⟨?_, ?_, ?_, hK₀.loads, hK₀.nots, hK₀.owed⟩
            · dsimp only
              split
              · simp [hK.n]
              · rw [(gain_same ..).1]; simp [hK.n]
            · dsimp only
              split
              · exact bnds_push hK.bnds z
              · rename_i hc
                refine bnds_gain hK.bnds hK.n ?_ hz'
                cases w32 <;> simp_all
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · refine ⟨⟨Vl.ok_mono oa.1 (by simp), Vl.ok_mono ob.1 (by simp), by simp [Vl.ok, hn]⟩, ?_⟩
                dsimp only
                rw [Vl.ev_push oa.1, Vl.ev_push ob.1, hn, Vl.ev_new]; exact hz'
              · exact hK₀.done q hq
          obtain ⟨m', hs, res, r1, r2⟩ := ih k (n + 1) _ _ (ρ.push z) (ρ'.push z) m res' (h.push z hn) hK' (by simp [hn]) e
          exact ⟨m', by rw [← stores_grow (.push ρ' z) K.owed m hK.owed]; exact hs, res, ⟨_, ⟨z, hz, rfl⟩, r1⟩, r2⟩
      · cases e
    · -- bytes the other way round
      rename_i en a k _ _ _
      split at e
      · rename_i c ha
        have oa := h.vl ha
        obtain ⟨m', hs, res, r1, r2⟩ := ih k n _ K (ρ.push (evalEndian en c)) ρ' m res' (h.known rfl rfl) hK hn e
        exact ⟨m', hs, res, by simp only [gtree, gop, Option.bind_some, ← oa.2]; exact r1, r2⟩
      · rename_i a' _ ha
        have oa := h.vl ha
        simp only [gtree, gop, oa.2, Option.bind_some] at e ⊢
        obtain ⟨m', hs, r⟩ := ih k (n + 1) _ _ _ _ m res' (h.push _ hn) (hK.grow (.push ρ' _) (by simp [hn])) (by simp [hn]) e
        exact ⟨m', by rw [← stores_grow (.push ρ' _) K.owed m hK.owed]; exact hs, r⟩
      · cases e
    · -- a load
      rename_i w₀ a k _ _ _
      split at e
      rotate_left
      · cases e
      rename_i a' ha
      have oa := h.vl ha
      -- one that is only added
      have load : ∀ (w : MemWidth) (a' : Vl), gtree ver (if a'.ok n = true then .op (.load w a') (GTree.sift ver size A f (.op (.load w₀ a) k) (n + 1) ν
            { K with σ := ({ K.σ with n := n + 1 }).bound (.v n 0) 0 (top w), loads := (w, a', .v n 0) :: K.loads }) else .miss) ρ' m = some res' →
          ∃ m', stores ρ' K.owed m = some m' ∧ ∃ res, gtree ver (.op (.load w₀ a) k) ρ m' = some res ∧ Alike size A res res' := by
        intro w a' e
        split at e
        rotate_left
        · cases e
        rename_i oa
        rw [hn] at oa
        simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := e
        have hK₀ := hK.grow (.push ρ' z) (n := n + 1) (by simp [hn])
        have hK' : Holds ver { K with σ := ({ K.σ with n := n + 1 }).bound (.v n 0) 0 (top w), loads := (w, a', .v n 0) :: K.loads } (ρ'.push z) m := by
          refine ⟨?_, ?_, hK₀.done, ?_, hK₀.nots, hK₀.owed⟩
          · rw [(bound_same ..).1]; simp [hn]
          · refine bnds_bound (σ := { K.σ with n := n + 1 }) (bnds_push hK.bnds z) (by simp [Vl.ok, hn]) (u64_lo _) ?_
            rw [hn, Vl.ev_new]; exact load_le hz
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨⟨Vl.ok_mono oa (by simp), by simp [Vl.ok, hn]⟩, by dsimp only; rw [Vl.ev_push oa, hn, Vl.ev_new]; exact hz⟩
            · exact hK₀.loads q hq
        obtain ⟨m', hs, r⟩ := ih _ (n + 1) _ _ ρ (ρ'.push z) m res' (h.grow (.push ρ' z)) hK' (by simp [hn]) e
        exact ⟨m', by rw [← stores_grow (.push ρ' z) K.owed m hK.owed]; exact hs, r⟩
      split at e
      · cases e
      rename_i hf
      have hf : K.free w₀ a' = true := by simpa using hf
      split at e
      · rename_i x hx
        obtain ⟨g1, g2⟩ := word_sound hK hx
        split at e
        · exact load _ _ e
        · rw [oa.2] at g2
          obtain ⟨m', hs, res, r1, r2⟩ := ih k n _ K (ρ.push (x.ev ρ')) ρ' m res' (h.known g1 rfl) hK hn e
          have g3 := stores_load hK.bnds hf hs
          rw [oa.2, g2] at g3
          exact ⟨m', hs, res, by simp only [gtree, gop, g3, Option.map_some, Option.bind_some]; exact r1, r2⟩
      · exact load _ _ e
    · -- a store
      rename_i w a x k _ _ _
      split at e
      · rename_i a' x' ha hx
        have oa := h.vl ha; have ox := h.vl hx
        split at e
        · cases e
        split at e
        · -- at once
          rename_i hq
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hq
          simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
          obtain ⟨_, ⟨m₁, hm, rfl⟩, e⟩ := e
          obtain ⟨m', hs, res, r1, r2⟩ := ih k n ν _ ρ ρ' m₁ res' h (hK.store hm) hn e
          rw [oa.2, ox.2] at hm
          have hs : stores ρ' K.owed m₁ = some m' := hs
          rw [hq.1] at hs ⊢
          cases hs
          exact ⟨m, rfl, res, ⟨_, ⟨m₁, hm, rfl⟩, r1⟩, r2⟩
        · -- later
          have ho : ∀ q ∈ K.owed ++ [(w, a', x')], q.2.1.ok ρ'.size = true ∧ q.2.2.ok ρ'.size = true := by
            intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hK.owed q hq
            · rw [List.mem_singleton] at hq; subst hq; exact ⟨oa.1, ox.1⟩
          have hK' : Holds ver { K with owed := K.owed ++ [(w, a', x')] } ρ' m := ⟨hK.n, hK.bnds, hK.done, hK.loads, hK.nots, ho⟩
          obtain ⟨m', hs, res, r1, r2⟩ := ih k n ν _ ρ ρ' m res' h hK' hn e
          rw [stores_last, Option.bind_eq_some_iff] at hs
          obtain ⟨m₁, h1, h2⟩ := hs
          dsimp only at h2
          rw [oa.2, ox.2] at h2
          exact ⟨m₁, h1, res, by simp only [gtree, gop, h2, Option.map_some, Option.bind_some]; exact r1, r2⟩
      · cases e
    · -- a question
      rename_i w32 c a b y k _ _ _
      split at e
      · rename_i a' b' ha hb
        have oa := h.vl ha; have ob := h.vl hb
        split at e
        · rename_i hq
          have hq := known_sound hK hq
          rw [oa.2, ob.2] at hq
          simp only [gtree, hq, ↓reduceIte]
          exact ih y n ν K ρ ρ' m res' h hK hn e
        · rename_i hq
          have hq := known_sound hK hq
          rw [oa.2, ob.2] at hq
          simp only [gtree, hq, Bool.false_eq_true, ↓reduceIte]
          exact ih k n ν K ρ ρ' m res' h hK hn e
        · simp only [gtree] at e ⊢
          split at e
          · rename_i hj
            have hK' := hK.side oa.1 ob.1 hj
            have hs := twins_sound hj
            rw [oa.2, ob.2] at hj
            simp only [hj, ↓reduceIte]
            have := ih y n _ _ ρ ρ' m res' (h.twin hs) (hK'.twin hs) hn e
            rw [stores_twin hs] at this
            exact this
          · rename_i hj
            have hK' := hK.side (yes := false) oa.1 ob.1 (by simpa using hj)
            have hs := twins_sound (yes := false) (by simpa using hj)
            rw [oa.2, ob.2] at hj
            have hj : jccV w32 c (a.ev ρ) (b.ev ρ) = false := by simpa using hj
            simp only [hj, Bool.false_eq_true, ↓reduceIte]
            have := ih k n _ _ ρ ρ' m res' (h.twin hs) (hK'.twin hs) hn e
            rw [stores_twin hs] at this
            exact this
      · cases e
    · -- a jump
      rename_i j args _ _ _
      split at e
      · rename_i l hl
        obtain ⟨g1, g2⟩ := all_array h hl
        split at e
        · cases e
        rename_i ho'
        have ho' : K.owed = [] := by simpa using ho'
        refine ⟨m, by rw [ho']; rfl, ?_⟩
        split at e
        · rename_i hs
          obtain ⟨e, hB⟩ := prove_sound hK.bnds e
          simp only [gtree, Option.some.injEq] at e ⊢
          subst e
          rw [g1]
          have hz : args.size = size j := by rw [g2, hs]
          refine ⟨_, rfl, .jump ⟨by simp [hz], fun b hb => ?_⟩⟩
          have ho : b.a.ok l.toArray.size = true := by rw [List.size_toArray, hs]; exact hA j b hb
          have := hB b hb
          rw [Vl.ev_sub b.a ho, g1] at this
          exact ⟨by simpa [hz] using hA j b hb, this.1, this.2⟩
        · cases e
      · cases e
    · -- the end
      split at e
      · rename_i r' u' hr hu
        split at e
        · cases e
        rename_i ho'
        have ho' : K.owed = [] := by simpa using ho'
        refine ⟨m, by rw [ho']; rfl, ?_⟩
        simp only [gtree, (h.vl hr).2, (h.vl hu).2, Option.some.injEq] at e
        subst e
        exact ⟨_, rfl, .done⟩
      · cases e
    · -- a call
      rename_i x regs u j args _ _ _
      split at e
      · rename_i regs' u' l hr hu hl
        split at e
        · cases e
        rename_i ho'
        have ho' : K.owed = [] := by simpa using ho'
        refine ⟨m, by rw [ho']; rfl, ?_⟩
        split at e
        · rename_i hs
          obtain ⟨hs, ho⟩ := hs
          obtain ⟨e, hB⟩ := prove_sound hK.bnds e
          have er := (all_array h hr).1
          simp only [gtree, er, (h.vl hu).2, Option.some.injEq] at e
          subst e
          refine ⟨_, rfl, .call fun y z => ?_⟩
          obtain ⟨g1, g2⟩ := all_array ((h.push y hn).push z (by simp [hn])) hl
          have hz : args.size = size j := by rw [g2, hs]
          refine ⟨g1.symm, by simp [hz], fun b hb => ?_⟩
          have hk : b.a.ok l.toArray.size = true := by rw [List.size_toArray, hs]; exact hA j b hb
          have hv : (b.a.sub l.toArray).ok ρ'.size = true := by rw [← hn]; exact List.all_eq_true.mp ho b hb
          have := hB b hb
          rw [← Vl.ev_push hv y, ← Vl.ev_push (Vl.ok_mono hv (by simp)) z, Vl.ev_sub b.a hk, g1] at this
          exact ⟨by simpa [hz] using hA j b hb, this.1, this.2⟩
        · cases e
      · cases e
    · cases e

/-! ## The graph -/

theorem same_ren {n : Nat} (h : ρ.size = n) : RenIs (sameRen n) ρ ρ where
  size := by simp [sameRen, h]
  is := by
    intro i x e
    simp only [sameRen, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn] at e
    split at e
    · rename_i hi; cases e; exact ⟨by simpa [Vl.ok, h] using hi, by simp [Vl.ev]⟩
    · cases e

theorem bounds_ok (n₀ : Nat) (size : Nat → Nat) (A : Nat → List Bnd) (n j : Nat) : ∀ b ∈ ((Array.range n).map (bounds size A)).getD j [], b.a.ok (sizes n₀ size j) = true := by
  intro b hb
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at hb
  cases h : (Array.range n)[j]? with
  | none => rw [h] at hb; cases hb
  | some i =>
    have : i = j := by obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp h; simpa using h2.symm
    subst this
    rw [h] at hb
    simp only [Option.map_some, Option.getD_some, bounds] at hb
    split at hb
    · cases hb
    · rename_i hi; rw [List.mem_filter] at hb; simpa [sizes, hi] using hb.2

variable {A : Nat → List Bnd} {n₀ : Nat}

/-- Values that a node of the new graph may start with. -/
abbrev Graph.Fine (G : Graph) (n₀ : Nat) (size : Nat → Nat) (A : Nat → List Bnd) : Nat → Vals → Prop := Kind.Fine (sizes n₀ size) (fun i => ((Array.range G.nodes.size).map (bounds size A)).getD i [])

theorem sift_node (G : Graph) {j : Nat} {ρ : Vals} {m : GuestMem} {res' : Res} (hs : G.Fine n₀ size A j ρ) (e : gtree ver ((G.sift ver n₀ size A).nodes.getD j .miss) ρ m = some res') :
    ∃ res, gtree ver (G.nodes.getD j .miss) ρ m = some res ∧ Alike (sizes n₀ size) (fun i => ((Array.range G.nodes.size).map (bounds size A)).getD i []) res res' := by
  simp only [Graph.sift, Array.getD_eq_getD_getElem? (xs := Array.mapIdx _ _), Array.getD_eq_getD_getElem? (xs := G.nodes), Array.getElem?_mapIdx] at e ⊢
  cases hj : G.nodes[j]? with
  | none => rw [hj] at e; cases e
  | some t =>
    rw [hj] at e
    obtain ⟨m', h, r⟩ := sift_tree (bounds_ok n₀ size A G.nodes.size) _ t _ _ _ ρ ρ m res' (same_ren hs.1)
      ⟨hs.1.symm, hs.2, (fun q hq => by cases hq), (fun q hq => by cases hq), (fun q hq => by cases hq), (fun q hq => by cases hq)⟩ hs.1.symm e
    cases h
    exact r

theorem sift_seg (G : Graph) : ∀ (f j : Nat) (ρ : Vals) (m : GuestMem) (res' : Res), G.Fine n₀ size A j ρ → gseg ver (G.sift ver n₀ size A) f j ρ m = some res' →
    ∃ res, gseg ver G f j ρ m = some res ∧ Alike (sizes n₀ size) (fun i => ((Array.range G.nodes.size).map (bounds size A)).getD i []) res res'
  | 0, _, _, _, _, _, e => by cases e
  | f + 1, j, ρ, m, res', hs, e => by
    unfold gseg at e ⊢
    cases ht : gtree ver ((G.sift ver n₀ size A).nodes.getD j .miss) ρ m with
    | none => rw [ht] at e; cases e
    | some r' =>
      obtain ⟨r, h1, h2⟩ := sift_node G hs ht
      rw [ht] at e
      rw [h1]
      cases h2 with
      | jump hj => exact sift_seg G f _ _ _ res' hj e
      | done => cases e; exact ⟨_, rfl, .done⟩
      | call a => cases e; exact ⟨_, rfl, .call a⟩

theorem sift_run {sys : SyscallHandler} (G : Graph) {f : Nat} {out : Outcome} : ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (rd rp : ByteArray), G.Fine n₀ size A j ρ →
    grun ver sys (G.sift ver n₀ size A) f n j ρ m rd rp = some out → grun ver sys G f n j ρ m rd rp = some out
  | 0, _, _, _, _, _, _, e => by cases e
  | n + 1, j, ρ, m, rd, rp, hs, e => by
    unfold grun at e ⊢
    cases ht : gseg ver (G.sift ver n₀ size A) f j ρ m with
    | none => rw [ht] at e; cases e
    | some r' =>
      obtain ⟨r, h1, h2⟩ := sift_seg G f j ρ m r' hs ht
      rw [ht] at e
      rw [h1]
      cases h2 with
      | jump hj => cases e
      | done => exact e
      | call h =>
        dsimp only at e ⊢
        split at e
        · rename_i hu
          rw [ite_eq_left hu]
          split at e
          · rename_i q hq
            obtain ⟨g1, g2⟩ := h q.regs[0]! q.cu.toUInt64
            rw [← g1] at e; exact sift_run G n _ _ _ _ _ g2 e
          · cases e
        · cases e

/-- **Whatever was asked first or not at all, the answers are the graph's.** -/
theorem sift_answers {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {G : Graph} {F : Nat} (h : Answers P sys L G F) (size : Nat → Nat) (A : Nat → List Bnd) :
    Answers P sys L (G.sift P.version (startSize L) size A) F := by
  intro p hp f n hf hcu out hg ho
  refine h hp hf hcu (sift_run (size := size) (A := A) G n 0 _ _ _ _ ⟨startVals_size hp, fun b hb => ?_⟩ hg) ho
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at hb
  cases h : (Array.range G.nodes.size)[0]? with
  | none => rw [h] at hb; cases hb
  | some i =>
    have : i = 0 := by obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp h; simpa using h2.symm
    subst this
    rw [h] at hb; cases hb

theorem sift_answersCut {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {c : HandoverCut} {G : Graph} {F : Nat} (h : AnswersCut P sys L c G F) (size : Nat → Nat) (A : Nat → List Bnd) :
    AnswersCut P sys L c (G.sift P.version (startSize L) size A) F := by
  intro p hp f n hf hcu out hg ho
  refine h hp hf hcu (sift_run (size := size) (A := A) G n 0 _ _ _ _ ⟨startVals_size hp, fun b hb => ?_⟩ hg) ho
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at hb
  cases h : (Array.range G.nodes.size)[0]? with
  | none => rw [h] at hb; cases hb
  | some i =>
    have : i = 0 := by obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp h; simpa using h2.symm
    subst this
    rw [h] at hb; cases hb

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.sift_answers
#trjitt_verify_axioms Trjitt.Decompile.Kind.sift_answersCut
