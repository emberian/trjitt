-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.EarlyRun

/-!
# What a host owes for running before the turn

`block_serial` (`EarlyRun.lean`) says that a block whose transactions run at their turn, or have a result taken that stands, is its transactions one after the other.
What a result is, that it stands, and what is written when it is taken are done by a host in C. This file is the list of what that code owes, one field for each
thing that no theorem can show, and the proof that nothing else is needed. The test or verify mode in emberdancer that exercises a field is named beside it.

Two hosts. `VersionTurn`: a result is taken if every account that the transaction names is still the version that was copied, and the images of the accounts are written.
`MarkTurn`: a result is taken if the marked places are what they were and the balances are in range, and the marked places are written.

* `VersionTurn.turn`, `MarkTurn.turn`: either is a `Turn`.
* `Course`, `course_serial`: a block of such turns is `serialGated`.

What is not here: that turns of transactions with a lock in common come in the order of the block (the dispatcher; `test_rdisp`, `test_sched`), and the threads.
A turn is one step here, from the comparison to the commit. That is `quiet`: whoever has the turn has the locks of the transaction.
-/

namespace Trjitt.Decompile.EarlyRun
open PathWindow

/-! ## By versions of whole accounts -/

/-- What an early run leaves. -/
structure Held (Name : Type) where
  /-- The accounts as they were copied for the run, each at its own time. -/
  copy : Bank
  /-- And the name that came with each copy. -/
  name : Nat → Name
  /-- The accounts as the run left the copies, and what it came to. -/
  image : Bank
  receipt : Receipt

/-- **A turn of the host that compares names**: from the bank `B` to `B'`, with the names `now` that the accounts have when it compares. -/
structure VersionTurn {Name : Type} (t : Tx) (h : Held Name) (now : Nat → Name) (B B' : Bank) (r : Receipt) : Prop where
  /-- **Names**: while an account has the name that came with a copy, it is that copy, in the fields of `AcctSt` (lamports, owner, length and data).
  Flags outside this model require a separate host check. A name must not be reused for different contents while the copy is held.
  emberdancer: `fd_accdb_read_named`, `fd_accdb_names`. `test_named_vs_commit`, `test_named_weave`, `test_named_class_full`, `test_named_recycled`. -/
  names : ∀ g, t.names g = true → now g = h.name g → B g = h.copy g
  /-- **Inputs**: what the transaction comes to is a function of the accounts that it names, and that function is the same for the early run and at the turn. `names` therefore has more than
  the message: the programdata of every program. All else is fixed for the transactions of the block: lookup tables and programs as the parent block left them, sysvars, the slot,
  features, rent, fees, epoch stakes, the queue of blockhashes. What is not fixed, the messages the block has had and its costs, is in the gate.
  emberdancer: early runs in `verify` mode, which run the transaction at its turn as well and compare. -/
  inputs : ∃ q, Runs t q
  /-- **The run**: the early run is the transaction on the copies, also where these are a mixture that never was the state of anything. It ends, and keeps to its own memory.
  emberdancer: `verify` mode, and `in_turn` mode for the run and what is kept of it. -/
  ran : t.run h.copy = some (h.image, h.receipt)
  /-- **Comparison** at the turn, of every account named. -/
  same : ∀ g, t.names g = true → now g = h.name g
  /-- **Commit**: the accounts named are as in the image, nothing else has changed since the comparison (`quiet`).
  emberdancer: `in_turn` mode commits every transaction from its result; the hash of the bank covers it. `verify` mode does not reach it, for there the other run is committed. -/
  commit : B' = fun g => if t.names g then h.image g else B g
  receipt : r = h.receipt

theorem VersionTurn.turn {Name : Type} {t : Tx} {h : Held Name} {now : Nat → Name} {B B' : Bank} {r : Receipt} (H : VersionTurn t h now B B' r) : Turn t B (B', r) := by
  obtain ⟨q, hq⟩ := H.inputs
  have := hq.take_named (fun g hg => H.names g hg (H.same g hg)) H.ran
  rw [H.commit, H.receipt]
  exact .runs this

/-! ## By marks -/

/-- What an early run leaves for a host that marks. -/
structure Marked where
  /-- The places that were read **or stored to**. -/
  marks : Marks
  /-- What was at the marked places before the run. The run itself writes to its copy, so this is not the copy as it is after it. -/
  before : Bank
  image : Bank
  /-- What was added to balances that the run did not read. -/
  moved : Moves
  /-- For every balance that was asked about: the start of the run had at least `lo` and less than `hi`, and the answers are the same for all in between. -/
  lo : Nat → Int
  hi : Nat → Int
  receipt : Receipt

/-- **A turn of the host that compares marked places.** `A` is the bank of the early run, which nobody has any more. -/
structure MarkTurn (t : Tx) (q : Look (Option (Change × Receipt))) (A : Bank) (h : Marked) (B B' : Bank) (r : Receipt) : Prop where
  /-- As above. -/
  inputs : Runs t q
  /-- **The run** on `A`: a change and what it came to. -/
  ran : ∃ c, (q.run A fun _ => 0).val = some (c, h.receipt) ∧
    /- **Stores are marked** like reads. -/
    (∀ g p, c.wr g p = true → h.marks g p = true) ∧
    /- A balance that is moved is not stored to. -/
    (∀ g, h.moved g ≠ 0 → c.wr g .lam = false) ∧
    /- The image is what the run left on its copy. -/
    h.image = c.on h.moved A
  moved : h.moved = (q.run A fun _ => 0).moved
  /-- **Reads are marked**: every place that the run read, in the virtual machine (native code, the interpreter), in system calls and calls to other programs (`Trjitt/RunReads.lean`
  has what these read), and in the runtime around it. What is read there and not marked counts as the whole account. -/
  reads : ∀ g p v, .place g p v ∈ (q.run A fun _ => 0).seen → h.marks g p = true
  /-- **Balances**: every question whether there is enough is in the bounds, the ones answered no in the upper one. -/
  floor : ∀ g, floorOf g (q.run A fun _ => 0).seen ≤ h.lo g
  ceil : ∀ g, h.hi g ≤ ceilOf g (q.run A fun _ => 0).seen
  /-- **The bytes from before** are those that the run started from. -/
  before : ∀ g p, h.marks g p = true → (h.before g).at p = (A g).at p
  /-- **Comparison** at the turn, of the marked places, -/
  same : ∀ g p, h.marks g p = true → (B g).at p = (h.before g).at p
  /-- and of every balance with its bounds. -/
  range : ∀ g, h.lo g ≤ ((B g).lam.toNat : Int) ∧ ((B g).lam.toNat : Int) < h.hi g
  /-- **Commit**: the marked places as in the image, moved balances with as much more or less, all else as it is now. -/
  commit : B' = fun g => let a := mix (h.marks g) (h.image g) (B g)
    if h.moved g = 0 then a else { a with lam := ((((B g).lam.toNat : Int) + h.moved g).toNat).toUInt64 }
  receipt : r = h.receipt

theorem MarkTurn.turn {t : Tx} {q : Look (Option (Change × Receipt))} {A : Bank} {h : Marked} {B B' : Bank} {r : Receipt} (H : MarkTurn t q A h B B' r) : Turn t B (B', r) := by
  obtain ⟨c, hv, hw, hl, hi⟩ := H.ran
  have hs : Stands (q.run A fun _ => 0).seen B := by
    rw [stands_iff]
    refine ⟨fun g p v m => ?_, fun g => ⟨Int.le_trans (H.floor g) (H.range g).1, Int.lt_of_lt_of_le (H.range g).2 (H.ceil g)⟩⟩
    have hk := H.reads g p v m
    rw [H.same g p hk, H.before g p hk]
    exact q.stands_self A _ _ m
  have hsame : ∀ g p, h.marks g p = true → (A g).at p = (B g).at p := fun g p hk => by rw [H.same g p hk, H.before g p hk]
  have he : B' = c.on (q.run A fun _ => 0).moved B := by
    rw [H.commit, ← H.moved, hi]
    funext g
    refine acct_ext fun p => ?_
    by_cases hm : h.moved g = 0
    · simp only [hm, ↓reduceIte]
      rw [marked_commit hw (fun g' _ g'' p hk => by
        rw [Bool.and_eq_true, decide_eq_true_eq] at hk
        exact hsame g'' p hk.2) hm]
    · have hn := hl g hm
      simp only [Change.on, hm, ↓reduceIte]
      cases p with
      | lam => simp only [AcctSt.at, mix, hn, Bool.false_eq_true, ↓reduceIte]
      | owner j =>
        have := mix_at (h.marks g) (c.on h.moved A g) (B g) (.owner j)
        simp only [Change.on, hm, ↓reduceIte] at this
        show (mix _ _ _).at (.owner j) = (mix (c.wr g) (c.vals g) (B g)).at (.owner j)
        rw [this, mix_at]
        exact rest h c hw hsame hm (.owner j) (by simp)
      | len =>
        have := mix_at (h.marks g) (c.on h.moved A g) (B g) .len
        simp only [Change.on, hm, ↓reduceIte] at this
        show (mix _ _ _).at .len = (mix (c.wr g) (c.vals g) (B g)).at .len
        rw [this, mix_at]
        exact rest h c hw hsame hm .len (by simp)
      | data j =>
        have := mix_at (h.marks g) (c.on h.moved A g) (B g) (.data j)
        simp only [Change.on, hm, ↓reduceIte] at this
        show (mix _ _ _).at (.data j) = (mix (c.wr g) (c.vals g) (B g)).at (.data j)
        rw [this, mix_at]
        exact rest h c hw hsame hm (.data j) (by simp)
  rw [he, H.receipt]
  exact .taken H.inputs hv hs
where
  /-- Places other than the balance do not see that it was moved. -/
  rest {A B : Bank} (h : Marked) (c : Change) (hw : ∀ g p, c.wr g p = true → h.marks g p = true) (hsame : ∀ g p, h.marks g p = true → (A g).at p = (B g).at p) {g : Nat} (_ : h.moved g ≠ 0)
      (p : Place) (hp : p ≠ .lam) :
      (if h.marks g p then ({ mix (c.wr g) (c.vals g) (A g) with lam := (((mix (c.wr g) (c.vals g) (A g)).lam.toNat + h.moved g).toNat).toUInt64 } : AcctSt).at p else (B g).at p) =
        if c.wr g p then (c.vals g).at p else (B g).at p := by
    have e : ({ mix (c.wr g) (c.vals g) (A g) with lam := (((mix (c.wr g) (c.vals g) (A g)).lam.toNat + h.moved g).toNat).toUInt64 } : AcctSt).at p = (mix (c.wr g) (c.vals g) (A g)).at p := by
      cases p <;> first | exact absurd rfl hp | rfl
    rw [e, mix_at]
    cases hk : h.marks g p with
    | true => simp only [↓reduceIte, hsame g p hk]
    | false =>
      cases hc : c.wr g p with
      | true => rw [hw g p hc] at hk; cases hk
      | false => rfl

/-! ## The block -/

/-- What a host does with a block: every transaction is executed at its turn, or its result is taken by names or by marks.

`gate`: **asked at the turn, not when the run was early.** The status cache, for the same message may have come earlier in the block, and the block's limits of cost.
emberdancer: `fd_exec_early_execute` asks the status cache before it takes a result. A block that is valid never has a message twice, so no replay exercises that. It needs a test of its own. -/
inductive Course {σ : Type} : List (Gated σ) → σ × Bank → σ × Bank → List Receipt → Prop where
  | nil {s} : Course [] s s []
  | executes {t : Gated σ} {ts s B B' r s' z rs} : t.tx.run B = some (B', r) → t.gate s r = some s' → Course ts (s', B') z rs → Course (t :: ts) (s, B) z (r :: rs)
  | versions {t : Gated σ} {ts s B B' r s' z rs} {Name : Type} {h : Held Name} {now : Nat → Name} : VersionTurn t.tx h now B B' r → t.gate s r = some s' → Course ts (s', B') z rs →
      Course (t :: ts) (s, B) z (r :: rs)
  /-- By the receipt of a kept path. The C that writes and compares it is trjitt's (`trjitt_path_run_receipt`, `trjitt_path_take`; `tests/path_take_conformance.c`). -/
  | path {t : Gated σ} {ts s B B' r s' z rs} : Turn t.tx B (B', r) → t.gate s r = some s' → Course ts (s', B') z rs → Course (t :: ts) (s, B) z (r :: rs)
  | marks {t : Gated σ} {ts s B B' r s' z rs} {q A h} : MarkTurn t.tx q A h B B' r → t.gate s r = some s' → Course ts (s', B') z rs → Course (t :: ts) (s, B) z (r :: rs)

/-- **A host that owes nothing gives the block's result.** -/
theorem course_serial {σ : Type} {ts : List (Gated σ)} {s z : σ × Bank} {rs : List Receipt} (h : Course ts s z rs) : serialGated ts s = some (z, rs) := by
  refine block_serial ?_
  induction h with
  | nil => exact .nil
  | executes h g _ ih => exact .cons (.runs h) g ih
  | path h g _ ih => exact .cons h g ih
  | versions h g _ ih => exact .cons h.turn g ih
  | marks h g _ ih => exact .cons h.turn g ih

/-! ## Hosts that keep all of it -/

namespace Witness

/-- By versions: the accounts that the transaction names are what they were, another one is not. -/
def busy : Bank := fun g => if g = 7 then acct 5 1 2 else early g

def left : Bank × Receipt := (payTx.run early).getD (early, ⟨0, none⟩)

/-- The special case where the contents themselves serve as names. For independent
    counters, see `byVersionNumbers`. -/
theorem byVersions : ∃ B' r, VersionTurn payTx (Name := AcctSt) ⟨early, early, left.1, left.2⟩ busy busy B' r ∧ (B' 7).lam = 5 ∧ (B' 1).lam = 101 := by
  have h7 : ∀ g, payTx.names g = true → busy g = early g := fun g hg => by
    have : g < 3 := by simpa [payTx] using hg
    simp only [busy, show g ≠ 7 by omega, ↓reduceIte]
  refine ⟨_, _, ⟨fun g _ e => e, ⟨payQ, payTx_runs⟩, rfl, h7, rfl, rfl⟩, ?_, ?_⟩ <;> decide

/-- A write to slot 7 increments just that slot's version. The version test
    detects the changed account, and all three named accounts still pass. -/
theorem byVersionNumbers :
    let saved := fun g : Nat => 10 + g
    let now := fun g => if g = 7 then saved g + 1 else saved g
    now 7 ≠ saved 7 ∧ (busy 7).lam ≠ (early 7).lam ∧
    (∀ g, now g = saved g → busy g = early g) ∧
    ∃ B' r, VersionTurn payTx ⟨early, saved, left.1, left.2⟩ now busy B' r ∧
      (B' 7).lam = 5 ∧ (B' 1).lam = 101 := by
  intro saved now
  have sound : ∀ g, now g = saved g → busy g = early g := by
    intro g he
    by_cases hg : g = 7
    · simp [now, hg] at he
    · simp [busy, hg]
  have same : ∀ g, payTx.names g = true → now g = saved g := by
    intro g hg
    have : g < 3 := by simpa [payTx] using hg
    simp [now, show g ≠ 7 by omega]
  refine ⟨by decide, by decide, sound, _, _,
    ⟨fun g _ => sound g, ⟨payQ, payTx_runs⟩, rfl, same, rfl, rfl⟩, ?_, ?_⟩ <;> decide

#trjitt_verify_axioms byVersionNumbers

/-- By marks: the payer has less than on the bank of the early run, account 1 has more, and another byte of account 2 has changed. Byte 0 is read, byte 1 stored to. -/
def later : Bank := bank 700 60 3 41 9

def held : Marked where
  marks g p := decide (g = 2 ∧ (p = .data 0 ∨ p = .data 1))
  before := early
  image := ((payQ.run early fun _ => 0).val.map fun x => x.1.on (payQ.run early fun _ => 0).moved early).getD early
  moved := (payQ.run early fun _ => 0).moved
  lo g := if g = 0 then 155 else 0
  hi _ := 2 ^ 64
  receipt := ⟨7, none⟩

theorem byMarks : ∃ B', MarkTurn payTx payQ early held later B' ⟨7, none⟩ ∧ (B' 0).lam = 595 ∧ (B' 1).lam = 160 ∧ (B' 2).lam = 3 ∧ (B' 2).data 1 = 42 := by
  have seen : (payQ.run early fun _ => 0).seen = [.least 0 5 true, .least 0 155 true, .place 2 (.data 0) 41] := by decide
  refine ⟨_, ⟨payTx_runs, ⟨_, rfl, fun g p h => ?_, fun g _ => ?_, rfl⟩, rfl, fun g p v h => ?_, fun g => ?_, fun g => ?_, fun _ _ _ => rfl, fun g p h => ?_, fun g => ?_, rfl, rfl⟩, ?_⟩
  · have h : g = 2 ∧ p = .data 1 := by simpa using h
    simp [held, h.1, h.2]
  · simp
  · rw [seen] at h
    simp only [List.mem_cons, reduceCtorEq, Ask.place.injEq, List.not_mem_nil, or_false, false_or] at h
    simp [held, h.1, h.2.1]
  · rw [seen]
    by_cases h : g = 0
    · subst h; decide
    · simp [floorOf, held, h, Ne.symm h]
  · rw [seen]
    simp [ceilOf, held]
  · have h : g = 2 ∧ (p = .data 0 ∨ p = .data 1) := by simpa [held] using h
    obtain ⟨rfl, rfl | rfl⟩ := h <;> decide
  · have := (later g).lam.toNat_lt
    refine ⟨?_, by simp only [held]; omega⟩
    by_cases h : g = 0
    · subst h; decide
    · simp only [held, h, ↓reduceIte]; omega
  · decide

end Witness

#trjitt_verify_axioms course_serial
#trjitt_verify_axioms Witness.byVersions
#trjitt_verify_axioms Witness.byMarks

end Trjitt.Decompile.EarlyRun
