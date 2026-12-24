-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.PathWindow
import Trjitt.Decompile.PathTakeSound

/-!
# Running before the turn

A host with idle processors runs a transaction before its turn, on the accounts as it finds them, and keeps the result. At the turn it takes
the result if that is what a run would give now, and runs the transaction otherwise.

* `Look`: a run, as the questions it asks. It reads places of accounts (`read`), asks whether a balance is at least a number (`atLeast`), and
  adds to balances (`move`). A balance that it only asks about and moves is not read.
* `Ask`: one question with its answer. What a run saw is the list of its questions; `Stands` says that a bank answers all of them alike.
* `Look.run_stands`: **then the run on that bank is the same**: same answer, same moves.
* `Change.on`: what a commit does at the turn. It writes the places that the run stored to, and adds what the run moved to the balances
  **as they are now**. Everything else stays as it is now.
* `path_take`: the same for a transaction that ran early on a kept path, by the rule of `PathTakeSound.lean`.
* `Turn`, `Block`: each transaction, in the order of the block, runs or has a result taken. `block_serial`: that is `serial`.
  Nothing is asked of the bank that an early run saw. It may be a mixture that never was the state of anything.

Three ways to do it wrong are at the end, each with its counterexample: `image_loses` (commit the whole account image although bytes changed that the run
did not read), `diff_loses` (commit the bytes that differ from those the run started from), and `floor_fails` (compare only the balance of now
with the floor).
-/

namespace Trjitt.Decompile.EarlyRun
open PathWindow

/-! ## Places -/

inductive Place where
  | lam
  | owner (j : Nat)
  | len
  | data (o : Nat)
  deriving DecidableEq, Repr

def _root_.Trjitt.Decompile.PathWindow.AcctSt.at (a : AcctSt) : Place → Nat
  | .lam => a.lam.toNat
  | .owner j => (a.owner j).toNat
  | .len => a.len
  | .data o => (a.data o).toNat

theorem acct_ext {a b : AcctSt} (h : ∀ p, a.at p = b.at p) : a = b := by
  obtain ⟨l, o, n, d⟩ := a
  obtain ⟨l', o', n', d'⟩ := b
  have h1 : l = l' := UInt64.toNat_inj.mp (h .lam)
  have h2 : o = o' := funext fun j => UInt8.toNat_inj.mp (h (.owner j))
  have h3 : n = n' := h .len
  have h4 : d = d' := funext fun j => UInt8.toNat_inj.mp (h (.data j))
  rw [h1, h2, h3, h4]

/-- Places of accounts. -/
abbrev Marks := Nat → Place → Bool

/-- `a` where `w` says so, else `b`. -/
def mix (w : Place → Bool) (a b : AcctSt) : AcctSt where
  lam := if w .lam then a.lam else b.lam
  owner j := if w (.owner j) then a.owner j else b.owner j
  len := if w .len then a.len else b.len
  data o := if w (.data o) then a.data o else b.data o

theorem mix_at (w : Place → Bool) (a b : AcctSt) (p : Place) : (mix w a b).at p = if w p then a.at p else b.at p := by
  cases p <;> simp only [mix, AcctSt.at] <;> split <;> rfl

/-- The banks have the same at the places `k`. -/
def Same (k : Marks) (A B : Bank) : Prop := ∀ g p, k g p = true → (A g).at p = (B g).at p

/-! ## A run as the questions it asks -/

inductive Look (α : Type) where
  | done (a : α)
  /-- Read a place. The balance of an account is seen with what the run has moved. -/
  | read (g : Nat) (p : Place) (k : Int → Look α)
  /-- Is there at least `x` in the account, with what the run has moved? -/
  | atLeast (g : Nat) (x : Int) (k : Bool → Look α)
  | move (g : Nat) (d : Int) (k : Look α)

/-- A question to the bank, with its answer. `least`: `x` is of the balance that the account had at the start. -/
inductive Ask where
  | place (g : Nat) (p : Place) (v : Nat)
  | least (g : Nat) (x : Int) (yes : Bool)
  deriving DecidableEq, Repr

/-- The bank `B` gives this answer. -/
def Ask.holds (B : Bank) : Ask → Prop
  | .place g p v => (B g).at p = v
  | .least g x yes => decide (x ≤ ((B g).lam.toNat : Int)) = yes

instance (B : Bank) (a : Ask) : Decidable (a.holds B) := by cases a <;> unfold Ask.holds <;> infer_instance

abbrev Moves := Nat → Int

/-- What a run comes to. `seen` is what a host has to write down. -/
structure Ran (α : Type) where
  val : α
  moved : Moves
  seen : List Ask

def seenAs (B : Bank) (m : Moves) (g : Nat) (p : Place) : Int := (B g).at p + if p = .lam then m g else 0

def Look.run {α : Type} (B : Bank) : Look α → Moves → Ran α
  | .done a, m => ⟨a, m, []⟩
  | .read g p k, m =>
    let r := (k (seenAs B m g p)).run B m
    { r with seen := .place g p ((B g).at p) :: r.seen }
  | .atLeast g x k, m =>
    let b := decide (x - m g ≤ ((B g).lam.toNat : Int))
    let r := (k b).run B m
    { r with seen := .least g (x - m g) b :: r.seen }
  | .move g d k, m => k.run B fun h => if h = g then m h + d else m h

/-- **What an early run saw is still so.** This is all that a host compares at the turn. -/
def Stands (seen : List Ask) (B : Bank) : Prop := ∀ a ∈ seen, a.holds B

instance (seen : List Ask) (B : Bank) : Decidable (Stands seen B) := by unfold Stands; infer_instance

/-- A bank stands by what was seen on it. -/
theorem Look.stands_self {α : Type} (B : Bank) : ∀ (q : Look α) (m : Moves), Stands (q.run B m).seen B
  | .done _, _ => by intro a h; cases h
  | .read g p k, m => by
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact (k _).stands_self B m a h
  | .atLeast g x k, m => by
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact (k _).stands_self B m a h
  | .move g d k, m => k.stands_self B _

/-- **Where everything stands that a run saw, the run is the same.** -/
theorem Look.run_stands {α : Type} {A B : Bank} : ∀ (q : Look α) (m : Moves), Stands (q.run A m).seen B → q.run B m = q.run A m
  | .done _, _, _ => rfl
  | .read g p k, m, h => by
    have h0 : (B g).at p = (A g).at p := h _ (List.mem_cons_self ..)
    have e : seenAs B m g p = seenAs A m g p := by unfold seenAs; rw [h0]
    have ih := (k (seenAs A m g p)).run_stands m fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [Look.run, e, ih, h0]
  | .atLeast g x k, m, h => by
    have h0 : decide (x - m g ≤ ((B g).lam.toNat : Int)) = decide (x - m g ≤ ((A g).lam.toNat : Int)) := h _ (List.mem_cons_self ..)
    have ih := (k (decide (x - m g ≤ ((A g).lam.toNat : Int)))).run_stands m fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [Look.run, h0, ih]
  | .move g d k, m, h => k.run_stands _ h

/-! ## Two numbers for a balance

The questions about one balance come to an interval: at least every `x` that was answered yes, and below every `x` that was answered no. -/

def floorOf (g : Nat) (seen : List Ask) : Int :=
  seen.foldr (fun a f => match a with | .least h x true => if h = g then max x f else f | _ => f) 0

def ceilOf (g : Nat) (seen : List Ask) : Int :=
  seen.foldr (fun a f => match a with | .least h x false => if h = g then min x f else f | _ => f) (2 ^ 64)

theorem room_iff (g : Nat) {n : Int} (h0 : 0 ≤ n) (h1 : n < 2 ^ 64) : ∀ seen : List Ask,
    (floorOf g seen ≤ n ∧ n < ceilOf g seen) ↔ ∀ x yes, .least g x yes ∈ seen → decide (x ≤ n) = yes
  | [] => by
    have e : floorOf g [] = 0 ∧ ceilOf g [] = 2 ^ 64 := ⟨rfl, rfl⟩
    simp only [e.1, e.2, h0, h1, List.not_mem_nil, false_implies, implies_true, and_self]
  | a :: l => by
    have ih := room_iff g h0 h1 l
    have cons : (∀ x yes, Ask.least g x yes ∈ a :: l → decide (x ≤ n) = yes) ↔
        (∀ x yes, a = Ask.least g x yes → decide (x ≤ n) = yes) ∧ ∀ x yes, Ask.least g x yes ∈ l → decide (x ≤ n) = yes := by
      constructor
      · exact fun h => ⟨fun x y e => h x y (e ▸ List.mem_cons_self ..), fun x y m => h x y (List.mem_cons_of_mem _ m)⟩
      · rintro ⟨h2, h3⟩ x y m
        rcases List.mem_cons.mp m with e | m
        · exact h2 x y e.symm
        · exact h3 x y m
    rw [cons, ← ih]
    cases a with
    | place h p v => simp [floorOf, ceilOf]
    | least h x yes =>
      by_cases e : h = g
      · subst e
        have one : (∀ y z, Ask.least h x yes = Ask.least h y z → decide (y ≤ n) = z) ↔ decide (x ≤ n) = yes :=
          ⟨fun H => H x yes rfl, fun H y z e => by cases e; exact H⟩
        rw [one]
        cases yes
        · have e1 : floorOf h (.least h x false :: l) = floorOf h l := rfl
          have e2 : ceilOf h (.least h x false :: l) = min x (ceilOf h l) := by simp [ceilOf]
          rw [e1, e2, decide_eq_false_iff_not]; omega
        · have e1 : floorOf h (.least h x true :: l) = max x (floorOf h l) := by simp [floorOf]
          have e2 : ceilOf h (.least h x true :: l) = ceilOf h l := rfl
          rw [e1, e2, decide_eq_true_eq]; omega
      · have : ∀ y z, Ask.least h x yes ≠ Ask.least g y z := fun y z c => e (Ask.least.inj c).1
        cases yes <;> simp [floorOf, ceilOf, e]

/-- **What a host keeps and compares**: the places read, with their values, and a floor and a ceiling for every balance that it asked about. -/
theorem stands_iff (seen : List Ask) (B : Bank) : Stands seen B ↔
    (∀ g p v, .place g p v ∈ seen → (B g).at p = v) ∧ ∀ g, floorOf g seen ≤ ((B g).lam.toNat : Int) ∧ ((B g).lam.toNat : Int) < ceilOf g seen := by
  have lt : ∀ g, ((B g).lam.toNat : Int) < 2 ^ 64 := fun g => by have := (B g).lam.toNat_lt; omega
  constructor
  · intro h
    exact ⟨fun g p v m => h _ m, fun g => (room_iff g (by omega) (lt g) seen).mpr fun x yes m => h _ m⟩
  · rintro ⟨h1, h2⟩ a m
    cases a with
    | place g p v => exact h1 g p v m
    | least g x yes => exact (room_iff g (by omega) (lt g) seen).mp (h2 g) x yes m

/-! ## The commit -/

/-- What a run stored, apart from the balances it moved. -/
structure Change where
  wr : Marks
  vals : Bank

/-- **The commit at the turn**, on the bank as it is now. An account that is left with nothing is gone, and its owner and data with it. So a run that takes from a balance and does not
read it still asks, at its end, whether 1 is left (or the rent minimum), and stores the whole account if not. -/
def Change.on (c : Change) (m : Moves) (B : Bank) : Bank := fun g =>
  let a := mix (c.wr g) (c.vals g) (B g)
  if m g = 0 then a else { a with lam := (((a.lam.toNat : Int) + m g).toNat).toUInt64 }

/-- **The transaction is the run `q`**: what it does with a bank is what `q` answers there, committed there; `names` has every account that `q` asks about or changes. -/
structure Runs (t : Tx) (q : Look (Option (Change × Receipt))) : Prop where
  run : ∀ B, t.run B = (q.run B fun _ => 0).val.map fun (c, r) => (c.on (q.run B fun _ => 0).moved B, r)
  asks : ∀ B, ∀ a ∈ (q.run B fun _ => 0).seen, match a with | .place g _ _ | .least g _ _ => t.names g = true
  stores : ∀ B c r, (q.run B fun _ => 0).val = some (c, r) → ∀ g, t.names g = false → (∀ p, c.wr g p = false) ∧ (q.run B fun _ => 0).moved g = 0

/-- **A result that stands is what the transaction gives now.** `A` is the bank of the early run, `B` that of the turn. -/
theorem Runs.take {t : Tx} {q : Look (Option (Change × Receipt))} (h : Runs t q) {A B : Bank} {c : Change} {r : Receipt}
    (hr : (q.run A fun _ => 0).val = some (c, r)) (hs : Stands (q.run A fun _ => 0).seen B) : t.run B = some (c.on (q.run A fun _ => 0).moved B, r) := by
  rw [h.run B, q.run_stands _ hs, hr]; rfl

theorem mix_none {w : Place → Bool} (h : ∀ p, w p = false) (a b : AcctSt) : mix w a b = b := acct_ext fun p => by rw [mix_at, h p]; rfl

/-- The half that `Tx.Ok.keeps` states. -/
theorem Runs.keeps {t : Tx} {q : Look (Option (Change × Receipt))} (h : Runs t q) {B : Bank} {o : Bank × Receipt} (hr : t.run B = some o) :
    ∀ g, t.names g = false → o.1 g = B g := by
  intro g hg
  rw [h.run B, Option.map_eq_some_iff] at hr
  obtain ⟨⟨c, r⟩, e, rfl⟩ := hr
  obtain ⟨h1, h2⟩ := h.stores B c r e g hg
  simp only [Change.on, h2, ↓reduceIte, mix_none h1]

/-- The other half: what a transaction comes to depends on the accounts that it names. **Versions of whole accounts are enough.** An account that is absent has a value,
`gone`, like any other. -/
theorem Runs.stands_named {t : Tx} {q : Look (Option (Change × Receipt))} (h : Runs t q) {A B : Bank} (hs : ∀ g, t.names g = true → B g = A g) :
    Stands (q.run A fun _ => 0).seen B := by
  intro a ha
  have hn := h.asks A a ha
  have := q.stands_self A _ a ha
  cases a with
  | place g p v => show (B g).at p = v; rw [hs g hn]; exact this
  | least g x y => show decide (x ≤ ((B g).lam.toNat : Int)) = y; rw [hs g hn]; exact this

/-- With versions of whole accounts a commit may as well put the image of every account that the transaction names. -/
theorem Runs.take_named {t : Tx} {q : Look (Option (Change × Receipt))} (h : Runs t q) {A B : Bank} (hs : ∀ g, t.names g = true → B g = A g) {o : Bank × Receipt}
    (hr : t.run A = some o) : t.run B = some (fun g => if t.names g then o.1 g else B g, o.2) := by
  have hr' := hr
  rw [h.run A, Option.map_eq_some_iff] at hr'
  obtain ⟨⟨c, r⟩, e, rfl⟩ := hr'
  rw [h.take e (h.stands_named hs)]
  congr 2
  funext g
  cases hg : t.names g with
  | true => simp only [↓reduceIte, Change.on, hs g hg]
  | false => obtain ⟨h1, h2⟩ := h.stores A c r e g hg; simp only [Bool.false_eq_true, ↓reduceIte, Change.on, h2, mix_none h1]

/-! ## Marks that are coarser than the run

A host marks pieces of an account and not bytes, and it has the image that the run left, not a list of stores. -/

/-- **What a host with marks may do**: `mk` has every place that the run read *and every place that it stored to*. Then the marked places of the image `out` that the early run left are
what the turn has to write. `out` is on the bank `A` of the early run; balances that were moved are apart. -/
theorem marked_commit {c : Change} {m : Moves} {A B : Bank} {mk : Marks} (hw : ∀ g p, c.wr g p = true → mk g p = true) (hs : ∀ g, m g = 0 → Same (fun h p => decide (h = g) && mk h p) A B)
    {g : Nat} (hm : m g = 0) : mix (mk g) (c.on m A g) (B g) = c.on m B g := by
  refine acct_ext fun p => ?_
  simp only [Change.on, hm, ↓reduceIte, mix_at]
  cases hk : mk g p with
  | true =>
    have := hs g hm g p (by simp [hk])
    simp only [↓reduceIte, this]
  | false =>
    cases hc : c.wr g p with
    | true => rw [hw g p hc] at hk; cases hk
    | false => rfl

/-! ## A result made on a kept path -/

/-- **The path's tape ran on the accounts `A`, after the fee, to `fin`.** At the turn the fee is taken from the bank as it is now, `B`, and its accounts have the path's shape. If they agree with `A`
by the path's footprint, then the transaction comes to the stores of `fin`, each moved by as much as its word has moved, written to the accounts of now. -/
theorem path_take {t : Tx} (h : t.Ok) {m : Member} (hm : t.path = some m) {A B B' : Bank} {F : FissionCert.Footprint} {fin : FissionCert.TSt} (hF : FissionCert.footprint m.cert.tape = some F)
    (hr : FissionCert.trun m.Ps m.cert.tape (m.view A) m.cert.tape.ops.toList { vals := m.cert.tape.consts } = some fin) (hp : m.pay B = some B') (hf : m.fits B' = true)
    (hA : FissionCert.Agrees F fin.vals (m.view A) (m.view B')) :
    t.run B = some (if m.cert.code = 0 then
        (m.writeBack B' (readAcct (FissionCert.applyStores (m.view B') (FissionCert.adjust (m.view A) (m.view B') F.marks fin.stores)) (m.view B')), ⟨fin.units.toNat, none⟩)
      else (B', ⟨fin.units.toNat, some m.cert.code⟩)) := by
  refine t.path_run h ?_
  rw [hm, Option.bind_some]
  unfold Member.onPath
  rw [hp, Option.bind_some, if_pos hf, FissionCert.take_sound hF hr hA]
  rfl

/-! ## The block -/

/-- **A transaction at its turn.** -/
inductive Turn (t : Tx) (B : Bank) : Bank × Receipt → Prop where
  | runs {o : Bank × Receipt} : t.run B = some o → Turn t B o
  /-- The result of a run on any bank `A`, whenever that was and whether or not there ever was such a bank. -/
  | taken {q : Look (Option (Change × Receipt))} {A : Bank} {c : Change} {r : Receipt} : Runs t q → (q.run A fun _ => 0).val = some (c, r) → Stands (q.run A fun _ => 0).seen B →
      Turn t B (c.on (q.run A fun _ => 0).moved B, r)
  /-- The result of a kept path. -/
  | path {m : Member} {A B' : Bank} {F : FissionCert.Footprint} {fin : FissionCert.TSt} : t.Ok → t.path = some m → FissionCert.footprint m.cert.tape = some F →
      FissionCert.trun m.Ps m.cert.tape (m.view A) m.cert.tape.ops.toList { vals := m.cert.tape.consts } = some fin → m.pay B = some B' → m.fits B' = true →
      FissionCert.Agrees F fin.vals (m.view A) (m.view B') →
      Turn t B (if m.cert.code = 0 then
        (m.writeBack B' (readAcct (FissionCert.applyStores (m.view B') (FissionCert.adjust (m.view A) (m.view B') F.marks fin.stores)) (m.view B')), ⟨fin.units.toNat, none⟩)
      else (B', ⟨fin.units.toNat, some m.cert.code⟩))

/-- What is kept with a block and not in accounts: which messages it has had, what it has cost. `none`: the block may not hold the transaction. -/
structure Gated (σ : Type) where
  tx : Tx
  gate : σ → Receipt → Option σ

/-- Every transaction in the order of the block, with the gate **at the turn**. -/
inductive Block {σ : Type} : List (Gated σ) → σ × Bank → σ × Bank → List Receipt → Prop where
  | nil {s} : Block [] s s []
  | cons {t : Gated σ} {ts s B B' r s' z rs} : Turn t.tx B (B', r) → t.gate s r = some s' → Block ts (s', B') z rs → Block (t :: ts) (s, B) z (r :: rs)

def serialGated {σ : Type} : List (Gated σ) → σ × Bank → Option ((σ × Bank) × List Receipt)
  | [], s => some (s, [])
  | t :: ts, (s, B) => (t.tx.run B).bind fun (B', r) => (t.gate s r).bind fun s' => (serialGated ts (s', B')).map fun (z, rs) => (z, r :: rs)

theorem Turn.run {t : Tx} {B : Bank} {o : Bank × Receipt} (h : Turn t B o) : t.run B = some o := by
  cases h with
  | runs h => exact h
  | taken hq hr hs => exact hq.take hr hs
  | path h hm hF hr hp hf hA => exact path_take h hm hF hr hp hf hA

/-- **Whatever ran early, and on whatever it ran, the block is its transactions one after the other.** -/
theorem block_serial {σ : Type} {ts : List (Gated σ)} {s z : σ × Bank} {rs : List Receipt} (h : Block ts s z rs) : serialGated ts s = some (z, rs) := by
  induction h with
  | nil => rfl
  | cons ht hg _ ih => simp only [serialGated, ht.run, Option.bind_some, hg, ih, Option.map_some]

/-- And there is always such a course: every transaction that is not taken can run. -/
theorem serial_block {σ : Type} : ∀ {ts : List (Gated σ)} {s z : σ × Bank} {rs : List Receipt}, serialGated ts s = some (z, rs) → Block ts s z rs
  | [], s, z, rs, h => by cases h; exact .nil
  | t :: ts, (s, B), z, rs, h => by
    unfold serialGated at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨B', r⟩, h1, s', h2, ⟨z', rs'⟩, h3, h4⟩ := h
    cases h4
    exact .cons (.runs h1) h2 (serial_block h3)

/-- Without a gate it is `serial`. -/
theorem serialGated_free : ∀ (ts : List Tx) (B : Bank), (serialGated (ts.map fun t => (⟨t, fun _ _ => some ()⟩ : Gated Unit)) ((), B)).map (fun x => (x.1.2, x.2)) = serial ts B
  | [], B => rfl
  | t :: ts, B => by
    simp only [List.map_cons, serialGated, serial, Option.bind_some]
    cases t.run B with
    | none => rfl
    | some o =>
      obtain ⟨B', r⟩ := o
      simp only [Option.bind_some, ← serialGated_free ts B', Option.map_map]
      rfl

/-! ## A transaction for which all of this holds

Account 0 pays 5 for the transaction and sends 100 to account 1, if it keeps 50. The transaction then reads the first byte of account 2 and stores one more to its second. -/

namespace Witness

def payQ : Look (Option (Change × Receipt)) :=
  .atLeast 0 5 fun fee => if fee then .move 0 (-5) (.atLeast 0 150 fun enough =>
    if enough then .move 0 (-100) (.move 1 100 (.read 2 (.data 0) fun v =>
      .done (some (⟨fun g p => decide (g = 2 ∧ p = .data 1), fun _ => ⟨0, fun _ => 0, 0, fun _ => (v + 1).toNat.toUInt8⟩⟩, ⟨7, none⟩))))
    else .done (some (⟨fun _ _ => false, fun _ => .gone⟩, ⟨3, some 1⟩))) else .done none

def payTx : Tx where
  run B := (payQ.run B fun _ => 0).val.map fun (c, r) => (c.on (payQ.run B fun _ => 0).moved B, r)
  names g := decide (g < 3)
  path := none

theorem payTx_runs : Runs payTx payQ where
  run _ := rfl
  asks B a ha := by
    revert ha
    simp only [payQ, Look.run]
    cases decide (5 - (0 : Int) ≤ ((B 0).lam.toNat : Int))
    · simp only [Look.run, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rintro rfl; rfl
    · simp only [Look.run, ↓reduceIte]
      cases decide (150 - ((0 : Int) + -5) ≤ ((B 0).lam.toNat : Int))
      · simp only [Look.run, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl) <;> rfl
      · simp only [Look.run, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl) <;> rfl
  stores B c r hr g hg := by
    have hg : 3 ≤ g := by simpa [payTx] using hg
    have g0 : g ≠ 0 := by omega
    have g1 : g ≠ 1 := by omega
    have g2 : g ≠ 2 := by omega
    revert hr
    simp only [payQ, Look.run]
    cases decide (5 - (0 : Int) ≤ ((B 0).lam.toNat : Int))
    · simp only [Look.run, Bool.false_eq_true, ↓reduceIte]
      intro hr; cases hr
    · simp only [Look.run, ↓reduceIte]
      cases decide (150 - ((0 : Int) + -5) ≤ ((B 0).lam.toNat : Int))
      · simp only [Look.run, Bool.false_eq_true, ↓reduceIte]
        intro hr; cases hr
        exact ⟨fun p => rfl, by simp [g0]⟩
      · simp only [Look.run, ↓reduceIte]
        intro hr; cases hr
        exact ⟨fun p => by simp [g2], by simp [g0, g1]⟩

def acct (lam : UInt64) (a b : UInt8) : AcctSt := ⟨lam, fun _ => 0, 2, fun o => if o = 0 then a else if o = 1 then b else 0⟩
def bank (l0 l1 l2 : UInt64) (a b : UInt8) : Bank := fun g => if g = 0 then acct l0 0 0 else if g = 1 then acct l1 0 0 else if g = 2 then acct l2 a b else .gone

/-- The bank of the early run, and that of the turn: the payer has less, the receiver more, and the byte that the run stores to is another. -/
def early : Bank := bank 1000 1 1 41 9
def now : Bank := bank 700 60 1 41 13

/-- The result stands although three accounts changed, -/
theorem stands : Stands (payQ.run early fun _ => 0).seen now := by decide

/-- and what is committed at the turn is what a run there gives. -/
theorem taken : ∃ c r, (payQ.run early fun _ => 0).val = some (c, r) ∧ payTx.run now = some (c.on (payQ.run early fun _ => 0).moved now, r) ∧
    (c.on (payQ.run early fun _ => 0).moved now 0).lam = 595 ∧ (c.on (payQ.run early fun _ => 0).moved now 1).lam = 160 ∧ (c.on (payQ.run early fun _ => 0).moved now 2).data 1 = 42 :=
  ⟨_, _, rfl, payTx_runs.take rfl stands, by decide, by decide, by decide⟩

/-- With 150 it cannot send 100 any more. The result does not stand. -/
theorem stale : ¬ Stands (payQ.run early fun _ => 0).seen (bank 150 60 1 41 13) := by decide

/-- And the block goes on. -/
theorem block : ∃ z rs, Block [(⟨payTx, fun n r => some (n + r.units)⟩ : Gated Nat), ⟨payTx, fun n r => some (n + r.units)⟩] (0, now) z rs ∧ z.1 = 14 ∧ (z.2 0).lam = 490 :=
  ⟨_, _, .cons (.taken payTx_runs (A := early) rfl stands) rfl (.cons (.runs rfl) rfl .nil), by decide, by decide⟩

end Witness

/-! ## Three ways to do it wrong -/

namespace Wrong
open Witness

/-- Stores 1 to byte 0 of account 2, whatever is there, and looks at nothing. -/
def blindQ : Look (Option (Change × Receipt)) := .done (some (⟨fun g p => decide (g = 2 ∧ p = .data 0), fun _ => ⟨0, fun _ => 0, 0, fun _ => 1⟩⟩, ⟨1, none⟩))

def blind : Tx where
  run B := (blindQ.run B fun _ => 0).val.map fun (c, r) => (c.on (blindQ.run B fun _ => 0).moved B, r)
  names g := decide (g = 2)
  path := none

/-- **The whole image loses what others did.** Byte 1 changed from 9 to 13 between the early run and the turn. The run did not read it, so its result stands. The image it left has the 9. -/
theorem image_loses : Stands (blindQ.run early fun _ => 0).seen now ∧ ∃ i o, blind.run early = some i ∧ blind.run now = some o ∧ (o.1 2).data 1 = 13 ∧ (i.1 2).data 1 = 9 :=
  ⟨by decide, _, _, rfl, rfl, by decide, by decide⟩

/-- **What differs from before the run is not what the run stored.** Byte 0 was 1 already on the bank of the early run, so image and copy do not differ there. By the turn it is 41. The turn has to
store a 1. A host that commits differences needs a mark for stores as for reads. -/
theorem diff_loses : Stands (blindQ.run (bank 1000 1 1 1 9) fun _ => 0).seen now ∧ ∃ i o, blind.run (bank 1000 1 1 1 9) = some i ∧ blind.run now = some o ∧
    (i.1 2).data 0 = (bank 1000 1 1 1 9 2).data 0 ∧ (o.1 2).data 0 = 1 ∧ (now 2).data 0 = 41 :=
  ⟨by decide, _, _, rfl, rfl, by decide, by decide, by decide⟩

/-- **A floor alone is not enough.** The early run could not send, for the account had 120: it failed. By the turn the account has 1000, which is above every number that the run asked about. The
run at the turn sends. A question that was answered with no gives a ceiling. -/
theorem floor_fails : ∃ c r i o, (payQ.run (bank 120 1 1 41 9) fun _ => 0).val = some (c, r) ∧ r.err = some 1 ∧ payTx.run (bank 120 1 1 41 9) = some i ∧ payTx.run early = some o ∧
    o.2.err = none ∧ (∀ x y, .least 0 x y ∈ (payQ.run (bank 120 1 1 41 9) fun _ => 0).seen → x ≤ ((early 0).lam.toNat : Int)) ∧ ¬ Stands (payQ.run (bank 120 1 1 41 9) fun _ => 0).seen early := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, by decide, ?_, by decide⟩
  intro x y h
  have e : (payQ.run (bank 120 1 1 41 9) fun _ => 0).seen = [.least 0 5 true, .least 0 155 false] := by decide
  rw [e] at h
  simp only [List.mem_cons, Ask.least.injEq, List.not_mem_nil, or_false] at h
  have l : (early 0).lam.toNat = 1000 := by decide
  rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rw [l] <;> decide

end Wrong

#trjitt_verify_axioms Look.run_stands
#trjitt_verify_axioms stands_iff
#trjitt_verify_axioms Runs.take_named
#trjitt_verify_axioms marked_commit
#trjitt_verify_axioms path_take
#trjitt_verify_axioms block_serial
#trjitt_verify_axioms Witness.block
#trjitt_verify_axioms Wrong.floor_fails

end Trjitt.Decompile.EarlyRun
