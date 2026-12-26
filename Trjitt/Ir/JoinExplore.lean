import Trjitt.AxiomGate
import Std.Data.TreeMap.Lemmas
import Trjitt.FastByteSlab
import Trjitt.SbpfSem

/-!
# Exploration with joins (`Trjitt.Ir.JoinExplore`)

A worklist driver shared by the per-slot partial evaluator (`Trjitt.Ir.SlotSpec`) and the static
contract analysis (`Trjitt.Analysis`). Both follow every path of a program from an abstract
state and fork at branches on per-call data. Followed as a tree, a run of such branches doubles
the number of paths each time. Here the paths wait for each other where they meet again:

* pending states are ordered by *program position*: the call sites of the active frames, then
  the loop headers around the current pc with their iteration counts, then the pc, each in
  reverse postorder of its function's control-flow graph. The state at the smallest position
  runs first, so every path into a join point arrives before any path leaves it;
* states at the same position may be replaced by an upper bound of both (`Machine.join`).

Which state runs next, and which pairs are joined, only affects how much is explored and how
precise the answer is. `run_good` is the induction principle that makes this precise: whatever
the order, a property of states that every step and every join pulls back from the successors
to the state holds for the initial state. Nothing is assumed about `Tables`, positions or the
`score` that picks the pair to join.
-/

namespace Trjitt.Ir.JoinExplore

/-! ## 1. Control-flow order (untrusted) -/

/-- Successors and register usage of the program, by instruction index. -/
structure FlowGraph where
  size  : Nat
  entry : Nat
  succs : Nat → List Nat
  /-- Entry of the function the call at this instruction enters, when it is known. -/
  callee : Nat → Option Nat
  /-- Registers read and registers written, one bit each. -/
  uses  : Nat → UInt16
  defs  : Nat → UInt16

@[inline] def rd (b : ByteArray) (i : Nat) : Nat := (FastByteSlab.baReadU32LE b (4 * i)).toNat
@[inline] def wr (b : ByteArray) (i v : Nat) : ByteArray :=
  FastByteSlab.baWriteU32LE b (4 * i) v.toUInt32

/-- Per-instruction tables (four bytes an entry), filled one function at a time when a call
    first reaches it. Empty while few paths are pending: they are then followed depth first,
    without merging. -/
structure Tables where
  /-- Reverse postorder number; `0` means the function was not analyzed yet. -/
  ord   : ByteArray
  /-- Innermost loop header around the instruction, plus one (a header is in its own loop). -/
  hdr   : ByteArray
  /-- For a loop header: the next enclosing header, plus one. -/
  outer : ByteArray
  /-- Edges entering the instruction, saturating at two. -/
  meets : ByteArray
  /-- Registers live before the instruction. -/
  live  : ByteArray
  next  : Nat
  deriving Inhabited

def Tables.none : Tables :=
  ⟨ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, 0⟩

def Tables.isNone (tb : Tables) : Bool := tb.next == 0

def Tables.zero (n : Nat) : Tables :=
  let z := Trjitt.Sbpf.zeroByteArray (4 * n)
  { ord := z, hdr := z, outer := z, meets := Trjitt.Sbpf.zeroByteArray n, live := z, next := 1 }

/-- Depth-first postorder of one function; visited instructions get the number `1`. -/
def postorder (g : FlowGraph) : Nat → List (Nat × List Nat) → ByteArray → ByteArray → Array Nat →
    ByteArray × ByteArray × Array Nat
  | 0, _, ord, meets, post => (ord, meets, post)
  | _ + 1, [], ord, meets, post => (ord, meets, post)
  | fuel + 1, (p, []) :: st, ord, meets, post => postorder g fuel st ord meets (post.push p)
  | fuel + 1, (p, q :: qs) :: st, ord, meets, post =>
    if q < g.size then
      let meets := meets.set! q (if meets.get! q == 0 then 1 else 2)
      if rd ord q == 0 then
        postorder g fuel ((q, g.succs q) :: (p, qs) :: st) (wr ord q 1) meets post
      else postorder g fuel ((p, qs) :: st) ord meets post
    else postorder g fuel ((p, qs) :: st) ord meets post

/-- One backward liveness pass over the postorder; the flag says whether anything changed. -/
def livePass (g : FlowGraph) (post : Array Nat) (live : ByteArray) : ByteArray × Bool :=
  post.foldl (init := (live, false)) fun (live, ch) p =>
    let out := (g.succs p).foldl (fun a q => a ||| (rd live q).toUInt16) 0
    let v := g.uses p ||| (out &&& (g.defs p ^^^ 0xffff))
    if v.toNat == rd live p then (live, ch) else (wr live p v.toNat, true)

def liveLoop (g : FlowGraph) (post : Array Nat) : Nat → ByteArray → ByteArray
  | 0, live => live
  | fuel + 1, live =>
    let (live, ch) := livePass g post live
    if ch then liveLoop g post fuel live else live

/-- Assign the header `h` to everything that reaches a back edge into `h` without passing `h`.
    `pred` lists predecessors by position in the function; `stamp` marks what was visited. -/
def loopBody (ord : ByteArray) (base h k : Nat) (pred : Array (List Nat)) :
    Nat → List Nat → ByteArray → Array Nat → ByteArray × Array Nat
  | 0, _, hdr, stamp => (hdr, stamp)
  | _ + 1, [], hdr, stamp => (hdr, stamp)
  | fuel + 1, p :: todo, hdr, stamp =>
    let i := rd ord p - base
    if stamp[i]! == k || rd ord p < rd ord h then loopBody ord base h k pred fuel todo hdr stamp
    else loopBody ord base h k pred fuel (pred[i]! ++ todo) (wr hdr p (h + 1)) (stamp.set! i k)

/-- Analyze the function entered at `entry`, unless its entry already has a number. -/
def Tables.addFunction (tb : Tables) (g : FlowGraph) (entry : Nat) : Tables :=
  if entry ≥ g.size || rd tb.ord entry != 0 then tb
  else
    match tb with
    | ⟨ord, hdr, outer, meets, live, base⟩ =>
      let (ord, meets, post) :=
        postorder g (4 * g.size + 4) [(entry, g.succs entry)] (wr ord entry 1) meets #[]
      let n := post.size
      let live := liveLoop g post 64 live
      let ord := (post.foldl (fun (ord, k) p => (wr ord p (base + (n - 1 - k)), k + 1)) (ord, 0)).1
      let pred := post.foldl (init := Array.replicate n ([] : List Nat)) fun pred p =>
        (g.succs p).foldl (fun pred q =>
          if q < g.size && rd ord q ≥ base then pred.modify (rd ord q - base) (p :: ·) else pred) pred
      let heads := post.foldr (init := (#[] : Array Nat)) fun h acc =>
        if pred[rd ord h - base]!.any (fun p => rd ord p ≥ rd ord h) then acc.push h else acc
      let (hdr, outer, _, _) := heads.foldl (init := (hdr, outer, Array.replicate n 0, 1))
        fun (hdr, outer, stamp, k) h =>
          let outer := wr outer h (rd hdr h)
          let hi := rd ord h - base
          let todo := pred[hi]!.filter (fun p => rd ord p ≥ rd ord h)
          let (hdr, stamp) :=
            loopBody ord base h k pred (4 * g.size + 4) todo (wr hdr h (h + 1)) (stamp.set! hi k)
          (hdr, outer, stamp, k + 1)
      ⟨ord, hdr, outer, meets, live, base + n⟩

/-! ## 2. Program positions (untrusted) -/

/-- Position in one function: the loops around the pc, outermost first, with iteration counts. -/
structure Local where
  loops : List (Nat × Nat)
  pc    : Nat
  deriving Inhabited

/-- Position of a state: the current function and the suspended callers, innermost first, each
    caller with the flattened key of everything up to its call site. -/
structure Pos where
  here  : Local
  outer : List (Local × List Nat)
  deriving Inhabited

/-- Loop headers around `pc`, outermost first. -/
def nest (tb : Tables) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, h, acc => if h == 0 then acc else nest tb fuel (rd tb.outer (h - 1)) ((h - 1) :: acc)

/-- Iteration counts after moving to `pc`: loops still around `pc` keep their count, a back
    edge to a header adds one and forgets the loops inside, entered loops start at zero. -/
def nestMove (pc : Nat) (back : Bool) : List Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _ => []
  | h :: hs, (h', i) :: r =>
    if h == h' then
      if h == pc && back then [(h, i + 1)] else (h, i) :: nestMove pc back hs r
    else (h, 0) :: hs.map (·, 0)
  | h :: hs, [] => (h, 0) :: hs.map (·, 0)

def Local.move (tb : Tables) (l : Local) (pc : Nat) : Local :=
  ⟨nestMove pc (rd tb.ord pc ≤ rd tb.ord l.pc) (nest tb 64 (rd tb.hdr pc) []) l.loops, pc⟩

def Local.key (tb : Tables) (l : Local) (before : List Nat) : List Nat :=
  before ++ l.loops.foldr (fun (h, i) r => rd tb.ord h :: i :: r) [rd tb.ord l.pc]

def Pos.key (tb : Tables) (p : Pos) : List Nat :=
  p.here.key tb (match p.outer with | (_, k) :: _ => k | [] => [])

/-- Lexicographic order; a caller at a call site comes before the callee's instructions. -/
def cmpKey : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else cmpKey as bs

/-- Enter the function at `entry` from the call site `pc`. -/
def Pos.enter (tb : Tables) (p : Pos) (pc entry : Nat) : Pos :=
  let l := p.here.move tb pc
  ⟨⟨[], entry⟩, (l, (Pos.mk l p.outer).key tb) :: p.outer⟩

/-- Position of a state with call sites `sites` (outermost first) at `pc`, analyzing the
    functions it is in. Loop counts start at zero. -/
def locate (g : FlowGraph) (tb : Tables) (sites : List Nat) (pc : Nat) : Tables × Pos :=
  let tb := tb.addFunction g g.entry
  let (tb, p) := sites.foldl (init := (tb, (⟨⟨[], g.entry⟩, []⟩ : Pos))) fun (tb, p) site =>
    let entry := (g.callee site).getD pc
    (tb.addFunction g entry, p.enter tb site entry)
  (tb, { p with here := p.here.move tb pc })

/-- Follow one step from `pc` at call depth `d` to `pc'` at depth `d'`. The flag says whether
    another path may meet the state there. -/
def advance (g : FlowGraph) (tb : Tables) (p : Pos) (pc d pc' d' : Nat) : Tables × Pos × Bool :=
  if tb.isNone then (tb, p, false)
  else if d' > d then
    let p := p.enter tb pc pc'
    (tb.addFunction g pc', p, true)
  else if d' < d then
    match p.outer with
    | (l, _) :: r => (tb, ⟨l.move tb pc', r⟩, true)
    | [] => (tb, ⟨⟨[], pc'⟩, []⟩, true)
  else if pc' < tb.meets.size && tb.meets.get! pc' ≥ 2 then (tb, { p with here := p.here.move tb pc' }, true)
  else (tb, p, false)

/-- The position of an arm of a fork. -/
def advanceArm (tb : Tables) (p : Pos) (pc' : Nat) : Pos := { p with here := p.here.move tb pc' }

/-- The position of the second state of a step from `pc` at depth `d`: an arm of a fork, or inside a function that the step calls. -/
def advanceOther (g : FlowGraph) (tb : Tables) (p : Pos) (pc d pc' d' : Nat) : Tables × Pos :=
  if d' = d then (tb, advanceArm tb p pc') else
  let (tb, p, _) := advance g tb p pc d pc' d'
  (tb, p)

/-! ## 3. The worklist -/

/-- Successors of one step. -/
inductive Out (σ : Type) where
  | done
  | one (x : σ)
  | two (x y : σ)

def Out.succs {σ : Type} : Out σ → List σ
  | .done => []
  | .one x => [x]
  | .two x y => [x, y]

/-- What is explored: states `σ`, an accumulator `α`, refusals `ε`. -/
structure Machine (σ α ε : Type) where
  graph : FlowGraph
  pc    : σ → Nat
  depth : σ → Nat
  /-- Call sites of the active frames, outermost first. -/
  sites : σ → List Nat
  step  : σ → α → Except ε (Out σ × α)
  /-- An upper bound of two states. -/
  join  : σ → σ → Option σ
  /-- Precision lost by joining, given the live registers; a value above the limit may be cut
      short. `0` means nothing is lost. Untrusted. -/
  score : UInt16 → σ → σ → Nat → Nat
  /-- Count one join. -/
  joined : α → α
  outOfFuel : σ → ε

/-- When to join: states that lose nothing always; otherwise once `soft` others wait at the same
    position; a pair whose join loses an address (`score ≥ dear`) only once `hard` do. -/
structure Policy where
  soft : Nat
  hard : Nat
  dear : Nat := 100
  /-- Pending paths from which on paths are ordered and merged. -/
  late : Nat := 8

structure Pending (σ : Type) where
  st  : σ
  pos : Pos
  key : List Nat

/-- Pending states at a single position, newest first. The queue starts
    as one stack at the empty key. After placement it holds one nonempty
    bucket per position, ordered lexicographically by the tree. -/
structure Work (σ : Type) where
  size : Nat
  buckets : Std.TreeMap (List Nat) (Pending σ × List (Pending σ))

namespace Work
variable {σ : Type}

def empty : Work σ := ⟨0, ∅⟩

def push (q : Work σ) (p : Pending σ) : Work σ :=
  let tail := match q.buckets[p.key]? with
    | none => []
    | some (w, ws) => w :: ws
  ⟨q.size + 1, q.buckets.insert p.key (p, tail)⟩

/-- Replace one bucket after removing exactly one of its entries. -/
def drop (q : Work σ) (key : List Nat) (rest : List (Pending σ)) : Work σ :=
  ⟨q.size - 1, match rest with
    | [] => q.buckets.erase key
    | w :: ws => q.buckets.insert key (w, ws)⟩

/-- Only collected once, at the transition from depth-first to ordered exploration. -/
def items (q : Work σ) : List (Pending σ) :=
  q.buckets.toList.flatMap fun (_, w, ws) => w :: ws

instance : Membership (Pending σ) (Work σ) where
  mem q p := ∃ k : List Nat, ∃ w ws, q.buckets[k]? = some (w, ws) ∧ p ∈ w :: ws

theorem mem_items {q : Work σ} {p : Pending σ} (hp : p ∈ q) : p ∈ q.items := by
  obtain ⟨k, w, ws, h, hp⟩ := hp
  exact List.mem_flatMap.mpr ⟨(k, w, ws), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h, hp⟩

/-- A reducible specification for kernel-evaluated analyses. Native runs
    only descend the tree to the least key and look up its bucket. -/
def top (q : Work σ) := q.buckets.toList.head?

def topFast (q : Work σ) : Option (List Nat × Pending σ × List (Pending σ)) :=
  q.buckets.minKey?.bind fun k => q.buckets[k]?.map (k, ·)

@[csimp] theorem top_eq_fast : @top = @topFast := by
  funext σ q
  unfold top topFast
  rw [Std.TreeMap.minKey?_eq_head?_keys, ← Std.TreeMap.map_fst_toList_eq_keys]
  cases h : q.buckets.toList with
  | nil => rfl
  | cons e l =>
    obtain ⟨k, v⟩ := e
    have hk : q.buckets[k]? = some v :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by rw [h]; exact List.mem_cons_self)
    simp [hk]

theorem top_get {q : Work σ} {k : List Nat} {w : Pending σ} {ws : List (Pending σ)}
    (h : q.top = some (k, w, ws)) : q.buckets[k]? = some (w, ws) :=
  Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_head? h)

theorem no_min {q : Work σ} (h : q.top = none) (p : Pending σ) : p ∉ q := by
  intro hp
  have := mem_items hp
  simp [items, List.head?_eq_none_iff.mp h] at this

theorem mem_push (p : Pending σ) (q : Work σ) (x : Pending σ) (h : x = p ∨ x ∈ q) :
    x ∈ q.push p := by
  rcases h with rfl | ⟨k, w, ws, hk, hx⟩
  · exact ⟨_, _, _, Std.TreeMap.getElem?_insert_self, List.mem_cons_self⟩
  · by_cases he : p.key = k
    · subst k
      refine ⟨p.key, _, _, Std.TreeMap.getElem?_insert_self, List.mem_cons_of_mem _ ?_⟩
      rwa [hk]
    · refine ⟨k, w, ws, ?_, hx⟩
      simp only [push, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, he, ↓reduceIte, hk]

theorem mem_drop {q : Work σ} {k : List Nat} {w : Pending σ} {ws : List (Pending σ)}
    (h : q.top = some (k, w, ws)) (x : Pending σ) (rest : List (Pending σ))
    (hr : ∀ p ∈ w :: ws, p = x ∨ p ∈ rest) :
    ∀ p ∈ q, p = x ∨ p ∈ q.drop k rest := by
  rintro p ⟨i, y, ys, hi, hp⟩
  by_cases he : k = i
  · subst i
    have hk : q.buckets[k]? = some (w, ws) := top_get h
    rw [hk] at hi
    cases hi
    rcases hr _ hp with rfl | hm
    · exact .inl rfl
    · cases rest with
      | nil => cases hm
      | cons r rs => exact .inr ⟨k, r, rs, Std.TreeMap.getElem?_insert_self, hm⟩
  · refine .inr ⟨i, y, ys, ?_, hp⟩
    cases rest <;> simp only [drop, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase,
      Std.compare_eq_iff_eq, he, ↓reduceIte, hi]

end Work

/-- Remove the entry at index `i`. -/
def takeAt {σ : Type} : Nat → List (Pending σ) → Option (Pending σ × List (Pending σ))
  | _, [] => none
  | 0, p :: r => some (p, r)
  | i + 1, p :: r =>
    match takeAt i r with
    | none => none
    | some (q, r') => some (q, p :: r')

/-- Best partner among the entries at position `key`: how many there are, its index and its
    score. -/
def best {σ : Type} (score : σ → Nat → Nat) (key : List Nat) :
    List (Pending σ) → Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | [], _, b => b
  | q :: r, i, (n, bi, bs) =>
    if bs == 0 then (n, bi, bs)
    else if cmpKey q.key key == .eq then
      let s := score q.st bs
      best score key r (i + 1) (if s < bs then (n + 1, i, s) else (n + 1, bi, bs))
    else (n, bi, bs)

/-- Result of looking at the pending states on arrival at a join point. -/
inductive Shuffle (σ : Type) where
  /-- Run the state. -/
  | go (x : σ) (work : Work σ)
  /-- The state was joined into `x`: look again. -/
  | again (x : σ) (work : Work σ)
  /-- An earlier position must run first. -/
  | switch (x : σ) (pos : Pos) (work : Work σ)

def shuffle {σ α ε : Type} (M : Machine σ α ε) (pol : Policy) (tb : Tables) (x : σ) (pos : Pos)
    (work : Work σ) : Shuffle σ :=
  match work.top with
  | none => .go x work
  | some (k, w, ws) =>
    let key := pos.key tb
    match cmpKey key w.key with
    | .lt => .go x work
    | .gt => .switch w.st w.pos ((work.drop k ws).push ⟨x, pos, key⟩)
    | .eq =>
      let live := (rd tb.live (M.pc x)).toUInt16
      let (n, bi, bs) := best (fun y lim => M.score live x y lim) key (w :: ws) 0 (0, 0, 1000000)
      if n > 0 && (bs == 0 || (n ≥ pol.soft && (bs < pol.dear || n ≥ pol.hard))) then
        match takeAt bi (w :: ws) with
        | none => .go x work
        | some (q, rest) =>
          match M.join x q.st with
          | none => .go x work
          | some z => .again z (work.drop k rest)
      else .go x work

/-- Give every pending state its position and sort them. -/
def placeAll {σ α ε : Type} (M : Machine σ α ε) : Tables → List (Pending σ) → Tables × Work σ
  | tb, [] => (tb, .empty)
  | tb, p :: ps =>
    let (tb, pos) := locate M.graph tb (M.sites p.st) (M.pc p.st)
    let (tb, ps) := placeAll M tb ps
    (tb, ps.push ⟨p.st, pos, pos.key tb⟩)

/-- Explore from `x` and every pending state. `meet` says that `x` just arrived where paths may
    meet. `fuel` bounds steps, joins and switches together. -/
def run {σ α ε : Type} (M : Machine σ α ε) (pol : Policy) :
    Nat → Tables → σ → Pos → Bool → Work σ → α → Except ε α
  | 0, _, x, _, _, _, _ => .error (M.outOfFuel x)
  | fuel + 1, tb, x, pos, true, work, a =>
    match shuffle M pol tb x pos work with
    | .go x work => run M pol fuel tb x pos false work a
    | .again x work => run M pol fuel tb x pos true work (M.joined a)
    | .switch x pos work => run M pol fuel tb x pos true work a
  | fuel + 1, tb, x, pos, false, work, a =>
    let pc := M.pc x
    let d := M.depth x
    match M.step x a with
    | .error e => .error e
    | .ok (.done, a) =>
      match work.top with
      | none => .ok a
      | some (k, w, ws) => run M pol fuel tb w.st w.pos (!tb.isNone) (work.drop k ws) a
    | .ok (.one y, a) =>
      let (tb, pos, meet) := advance M.graph tb pos pc d (M.pc y) (M.depth y)
      run M pol fuel tb y pos meet work a
    | .ok (.two y z, a) =>
      if tb.isNone then
        if work.size < pol.late then run M pol fuel tb y pos false (work.push ⟨z, pos, []⟩) a
        else
          let (tb, pos) := locate M.graph (.zero M.graph.size) (M.sites y) (M.pc y)
          let (tb, work) := placeAll M tb (⟨z, pos, []⟩ :: work.items)
          run M pol fuel tb y pos true work a
      else
        let (tb, pz) := advanceOther M.graph tb pos pc d (M.pc z) (M.depth z)
        let py := advanceArm tb pos (M.pc y)
        run M pol fuel tb y py true (work.push ⟨z, pz, pz.key tb⟩) a

/-- Explore from a single state. -/
def explore {σ α ε : Type} (M : Machine σ α ε) (pol : Policy) (fuel : Nat) (x : σ) (a : α) :
    Except ε α :=
  run M pol fuel .none x ⟨⟨[], M.pc x⟩, []⟩ false .empty a

/-! ## 4. The induction principle -/

theorem placeAll_mem {σ α ε : Type} (M : Machine σ α ε) : ∀ (l : List (Pending σ)) (tb : Tables),
    ∀ p ∈ l, ∃ q ∈ (placeAll M tb l).2, q.st = p.st
  | [], _, p, hp => by cases hp
  | x :: xs, tb, p, hp => by
    simp only [placeAll]
    rcases List.mem_cons.mp hp with hp | hp
    · subst hp; exact ⟨_, Work.mem_push _ _ _ (Or.inl rfl), rfl⟩
    · obtain ⟨q, hq, he⟩ := placeAll_mem M xs _ p hp
      exact ⟨q, Work.mem_push _ _ _ (Or.inr hq), he⟩

theorem takeAt_mem {σ : Type} : ∀ (i : Nat) (l rest : List (Pending σ)) (q : Pending σ),
    takeAt i l = some (q, rest) → ∀ p ∈ l, p = q ∨ p ∈ rest
  | _, [], rest, q, h => by simp [takeAt] at h
  | 0, x :: r, rest, q, h => by
    simp only [takeAt] at h
    injection h with h; injection h with h1 h2; subst h1; subst h2
    intro p hp
    exact List.mem_cons.mp hp
  | i + 1, x :: r, rest, q, h => by
    simp only [takeAt] at h
    split at h
    · cases h
    · rename_i q' r' hr
      injection h with h; injection h with h1 h2; subst h1; subst h2
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst hp; exact Or.inr List.mem_cons_self
      · rcases takeAt_mem i r r' q' hr p hp with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- All of `x` and the pending states satisfy `P`. -/
def AllGood {σ : Type} (P : σ → Prop) (x : σ) (work : Work σ) : Prop :=
  P x ∧ ∀ p ∈ work, P p.st

theorem shuffle_good {σ α ε : Type} (M : Machine σ α ε) (pol : Policy) (tb : Tables) (x : σ)
    (pos : Pos) (work : Work σ) (P : σ → Prop)
    (hjoin : ∀ x y z, M.join x y = some z → P z → P x ∧ P y) :
    (∀ y w, shuffle M pol tb x pos work = .go y w → AllGood P y w → AllGood P x work) ∧
    (∀ y w, shuffle M pol tb x pos work = .again y w → AllGood P y w → AllGood P x work) ∧
    (∀ y p w, shuffle M pol tb x pos work = .switch y p w → AllGood P y w → AllGood P x work) := by
  unfold shuffle
  cases hm : work.top with
  | none =>
    exact ⟨fun y w h hg => (by cases h; exact hg),
      fun y w h => (by cases h), fun y p w h => (by cases h)⟩
  | some entry =>
    obtain ⟨k, w, ws⟩ := entry
    have hswitch : AllGood P w.st ((work.drop k ws).push ⟨x, pos, pos.key tb⟩) → AllGood P x work := by
      intro hg
      refine ⟨hg.2 ⟨x, pos, pos.key tb⟩ (Work.mem_push _ _ _ (Or.inl rfl)), fun p hp => ?_⟩
      rcases Work.mem_drop hm w ws (fun _ h => List.mem_cons.mp h) p hp with hp | hp
      · subst hp; exact hg.1
      · exact hg.2 p (Work.mem_push _ _ _ (Or.inr hp))
    have htake : ∀ i q rest z, takeAt i (w :: ws) = some (q, rest) → M.join x q.st = some z →
        AllGood P z (work.drop k rest) → AllGood P x work := by
      intro i q rest z ht hj hg
      obtain ⟨hx, hq⟩ := hjoin _ _ _ hj hg.1
      refine ⟨hx, fun p hp => ?_⟩
      rcases Work.mem_drop hm q rest (takeAt_mem i _ _ _ ht) p hp with h | h
      · subst h; exact hq
      · exact hg.2 p h
    have hgo : ∀ y v, Shuffle.go x work = Shuffle.go y v → AllGood P y v →
        AllGood P x work := by
      intro y v h hg; injection h with h1 h2; subst h1; subst h2; exact hg
    dsimp only
    refine ⟨fun y v h hg => ?_, fun y v h hg => ?_, fun y p v h hg => ?_⟩
    · split at h
      · exact hgo y v h hg
      · cases h
      · split at h
        · split at h
          · exact hgo y v h hg
          · split at h
            · exact hgo y v h hg
            · cases h
        · exact hgo y v h hg
    · split at h
      · cases h
      · cases h
      · split at h
        · split at h
          · cases h
          · rename_i ht
            split at h
            · cases h
            · rename_i hj
              injection h with h1 h2; subst h1; subst h2
              exact htake _ _ _ _ ht hj hg
        · cases h
    · split at h
      · cases h
      · injection h with h1 h2 h3; subst h1; subst h3
        exact hswitch hg
      · split at h
        · split at h
          · cases h
          · split at h <;> cases h
        · cases h

/-- **Induction over an exploration.** Let `le` be a preorder on accumulators that steps and
    joins increase, and `Good r x` a property of states (which may mention the final
    accumulator `r`) such that
    * a state is good when all its successors are, for every `r` above the step's accumulator;
    * two states are good when their join is.
    If the exploration answers `r`, the explored state and every pending state are good. A step may
    use the goodness of its successors to show that it increases the accumulator, so `le a r` can
    also say what is known about everything `r` collected after `a`. -/
theorem run_good' {σ α ε : Type} (M : Machine σ α ε) (pol : Policy) (le : α → α → Prop)
    (Good : α → σ → Prop) (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hnote : ∀ a, le a (M.joined a))
    (hstep : ∀ x a o a', M.step x a = .ok (o, a') → ∀ r, le a' r → (∀ y ∈ o.succs, Good r y) →
      le a r ∧ Good r x)
    (hjoin : ∀ x y z, M.join x y = some z → ∀ r, Good r z → Good r x ∧ Good r y) :
    ∀ (fuel : Nat) (tb : Tables) (x : σ) (pos : Pos) (meet : Bool) (work : Work σ)
      (a r : α), run M pol fuel tb x pos meet work a = .ok r →
      le a r ∧ AllGood (Good r) x work := by
  intro fuel
  induction fuel with
  | zero => intro tb x pos meet work a r h; simp only [run] at h; cases h
  | succ fuel ih =>
    intro tb x pos meet work a r h
    cases meet with
    | true =>
      simp only [run] at h
      obtain ⟨h1, h2, h3⟩ := shuffle_good M pol tb x pos work (Good r)
        (fun x y z hj hz => hjoin x y z hj r hz)
      split at h
      · rename_i y v hs
        have := ih _ _ _ _ _ _ _ h
        exact ⟨this.1, h1 _ _ hs this.2⟩
      · rename_i y v hs
        have := ih _ _ _ _ _ _ _ h
        exact ⟨htrans _ _ _ (hnote a) this.1, h2 _ _ hs this.2⟩
      · rename_i y p v hs
        have := ih _ _ _ _ _ _ _ h
        exact ⟨this.1, h3 _ _ _ hs this.2⟩
    | false =>
      simp only [run] at h
      split at h
      · cases h
      · rename_i a' hs
        split at h
        · rename_i hm
          injection h with h; subst h
          obtain ⟨g1, g2⟩ := hstep _ _ _ _ hs _ (hrefl _) (fun y hy => by cases hy)
          exact ⟨g1, g2, fun p hp => absurd hp (Work.no_min hm p)⟩
        · rename_i k w ws hm
          have := ih _ _ _ _ _ _ _ h
          obtain ⟨g1, g2⟩ := hstep _ _ _ _ hs _ this.1 (fun y hy => by cases hy)
          refine ⟨g1, g2, fun p hp => ?_⟩
          rcases Work.mem_drop hm w ws (fun _ h => List.mem_cons.mp h) p hp with hp | hp
          · subst hp; exact this.2.1
          · exact this.2.2 p hp
      · rename_i y a' hs
        have := ih _ _ _ _ _ _ _ h
        obtain ⟨g1, g2⟩ := hstep _ _ _ _ hs _ this.1
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact this.2.1)
        exact ⟨g1, g2, this.2.2⟩
      · rename_i y z a' hs
        have fin : le a' r → Good r y → Good r z → (∀ p ∈ work, Good r p.st) →
            le a r ∧ AllGood (Good r) x work := by
          intro h1 h2 h3 h4
          obtain ⟨g1, g2⟩ := hstep _ _ _ _ hs _ h1 (fun v hv => by
            rcases List.mem_cons.mp hv with hv | hv
            · subst hv; exact h2
            · rw [List.mem_singleton.mp hv]; exact h3)
          exact ⟨g1, g2, h4⟩
        split at h
        · split at h
          · have := ih _ _ _ _ _ _ _ h
            exact fin this.1 this.2.1 (this.2.2 _ (Work.mem_push _ _ _ (Or.inl rfl)))
              (fun p hp => this.2.2 p (Work.mem_push _ _ _ (Or.inr hp)))
          · have := ih _ _ _ _ _ _ _ h
            have hall : ∀ p ∈ (⟨z, _, []⟩ :: work.items : List (Pending σ)), Good r p.st := fun p hp => by
              obtain ⟨q, hq, he⟩ := placeAll_mem M _ _ p hp
              rw [← he]; exact this.2.2 q hq
            exact fin this.1 this.2.1 (hall _ List.mem_cons_self)
              (fun p hp => hall p (List.mem_cons_of_mem _ (Work.mem_items hp)))
        · have := ih _ _ _ _ _ _ _ h
          exact fin this.1 this.2.1 (this.2.2 _ (Work.mem_push _ _ _ (Or.inl rfl)))
            (fun p hp => this.2.2 p (Work.mem_push _ _ _ (Or.inr hp)))

/-- `run_good'` when steps increase the accumulator by themselves. -/
theorem run_good {σ α ε : Type} (M : Machine σ α ε) (pol : Policy) (le : α → α → Prop)
    (Good : α → σ → Prop) (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hnote : ∀ a, le a (M.joined a))
    (hmono : ∀ x a o a', M.step x a = .ok (o, a') → le a a')
    (hstep : ∀ x a o a', M.step x a = .ok (o, a') → ∀ r, le a' r → (∀ y ∈ o.succs, Good r y) →
      Good r x)
    (hjoin : ∀ x y z, M.join x y = some z → ∀ r, Good r z → Good r x ∧ Good r y) :
    ∀ (fuel : Nat) (tb : Tables) (x : σ) (pos : Pos) (meet : Bool) (work : Work σ)
      (a r : α), run M pol fuel tb x pos meet work a = .ok r →
      le a r ∧ AllGood (Good r) x work :=
  run_good' M pol le Good hrefl htrans hnote
    (fun x a o a' hs r hr hg => ⟨htrans _ _ _ (hmono x a o a' hs) hr, hstep x a o a' hs r hr hg⟩) hjoin

/-- `run_good'` for an exploration from one state. -/
theorem explore_good' {σ α ε : Type} (M : Machine σ α ε) (pol : Policy) (le : α → α → Prop)
    (Good : α → σ → Prop) (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hnote : ∀ a, le a (M.joined a))
    (hstep : ∀ x a o a', M.step x a = .ok (o, a') → ∀ r, le a' r → (∀ y ∈ o.succs, Good r y) →
      le a r ∧ Good r x)
    (hjoin : ∀ x y z, M.join x y = some z → ∀ r, Good r z → Good r x ∧ Good r y)
    (fuel : Nat) (x : σ) (a r : α) (h : explore M pol fuel x a = .ok r) :
    le a r ∧ Good r x :=
  let g := run_good' M pol le Good hrefl htrans hnote hstep hjoin fuel _ _ _ _ _ _ _ h
  ⟨g.1, g.2.1⟩

/-- `run_good` for an exploration from one state. -/
theorem explore_good {σ α ε : Type} (M : Machine σ α ε) (pol : Policy) (le : α → α → Prop)
    (Good : α → σ → Prop) (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hnote : ∀ a, le a (M.joined a))
    (hmono : ∀ x a o a', M.step x a = .ok (o, a') → le a a')
    (hstep : ∀ x a o a', M.step x a = .ok (o, a') → ∀ r, le a' r → (∀ y ∈ o.succs, Good r y) →
      Good r x)
    (hjoin : ∀ x y z, M.join x y = some z → ∀ r, Good r z → Good r x ∧ Good r y)
    (fuel : Nat) (x : σ) (a r : α) (h : explore M pol fuel x a = .ok r) :
    le a r ∧ Good r x :=
  let g := run_good M pol le Good hrefl htrans hnote hmono hstep hjoin fuel _ _ _ _ _ _ _ h
  ⟨g.1, g.2.1⟩

#trjitt_verify_axioms shuffle_good
#trjitt_verify_axioms run_good'
#trjitt_verify_axioms explore_good

end Trjitt.Ir.JoinExplore
