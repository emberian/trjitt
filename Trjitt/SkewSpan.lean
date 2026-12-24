-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate

/-!
# Implementations that never stand still together

A block of transactions is implemented by a window that commits once, the window by sBPF code, the code by an image that charges a
block's compute units before it runs it. Each layer has places where one can say what it has done, and the places of two layers
need not coincide. This file composes such layers without asking any of them to stop where another one does.

It is the part of François-René Rideau's *Towers* (`Towers/Skew`, in cubical Agda) that needs no homotopy: states are types,
runs between two states are types, laws are equations.

* `Comp`: states and runs. Two runs between the same states may differ, in what they cost or did.
* `Skew A C`: a bridge `A ← B → C`, the points of `B` at which a run of `C` may start (`realizeAt`) and those at which one may
  say what it did (`observeAt`). No point has to be both.
* `Observes S`: stopped after any run, `C` can go on to a point of the second kind by a run that passes the test `S`, and the
  bridge accounts for all of it. `ObservesWithin`: with a bound on the cost. `Realizes`: the other way round.
* `Skew.compose`: a state of the composite is one of each bridge with a common future of the two in the middle (`Cospan`), so
  that either layer may be ahead. `observes`, `realizes`, `splitInterprets`, `boundedLive`: what holds of both holds of the composite.
* `Residual`, `simulate_after_silent_slack`: a promise to go somewhere can be kept against a later request only if the two have
  a common future. `Branch.no_simulation`: without that, going ahead silently past an input that has not been read is wrong.
* `Meets`, `Meets.skew`: two deterministic machines that meet again and again give such an implementation.
-/

set_option autoImplicit false

namespace Trjitt.SkewSpan

/-! ## Computations -/

/-- States and the runs between them. -/
structure Comp where
  State : Type
  Run : State → State → Type
  stay : ∀ x, Run x x
  seq : ∀ {x y z}, Run x y → Run y z → Run x z
  stay_seq : ∀ {x y} (f : Run x y), seq (stay x) f = f
  seq_stay : ∀ {x y} (f : Run x y), seq f (stay y) = f
  assoc : ∀ {w x y z} (f : Run w x) (g : Run x y) (h : Run y z), seq (seq f g) h = seq f (seq g h)

attribute [simp] Comp.stay_seq Comp.seq_stay

/-- What an observer sees of runs, or what they cost: values of a monoid, given by its operations. -/
structure Effect (C : Comp) (E : Type) where
  none : E
  add : E → E → E
  none_add : ∀ e, add none e = e
  add_none : ∀ e, add e none = e
  of : ∀ {x y}, C.Run x y → E
  of_seq : ∀ {x y z} (f : C.Run x y) (g : C.Run y z), of (C.seq f g) = add (of f) (of g)

/-- A condition on runs. -/
abbrev Test (C : Comp) := ∀ {x y : C.State}, C.Run x y → Prop

/-- A map of states and runs. -/
structure Leg (B C : Comp) where
  at_ : B.State → C.State
  run : ∀ {x y}, B.Run x y → C.Run (at_ x) (at_ y)
  run_stay : ∀ x, run (B.stay x) = C.stay (at_ x)
  run_seq : ∀ {x y z} (f : B.Run x y) (g : B.Run y z), run (B.seq f g) = C.seq (run f) (run g)

/-! ## Skew implementations -/

/-- `A` implemented by `C`. -/
structure Skew (A C : Comp) where
  B : Comp
  up : Leg B A
  down : Leg B C
  RealizePt : Type
  ObservePt : Type
  realizeAt : RealizePt → B.State
  observeAt : ObservePt → B.State

namespace Skew
variable {A M C : Comp}

/-- A way back after `f`: some more of `C`, which passes `S`, to a point where the bridge accounts for all since `x`. -/
def Trip (I : Skew A C) (S : Test C) (x : I.B.State) {z : C.State} (f : C.Run (I.down.at_ x) z) : Prop :=
  ∃ (o : I.ObservePt) (g : I.B.Run x (I.observeAt o)) (k : C.Run z (I.down.at_ (I.observeAt o))), S k ∧ I.down.run g = C.seq f k

/-- Wherever `C` stops, it can go on to where it can say what it did. -/
def Observes (I : Skew A C) (S : Test C) : Prop := ∀ (r : I.RealizePt) {z} (f : C.Run (I.down.at_ (I.realizeAt r)) z), I.Trip S (I.realizeAt r) f

/-- The same with `A` and `C` exchanged. -/
def Realizes (I : Skew A C) (S : Test A) : Prop := ∀ (o : I.ObservePt) {z} (f : A.Run (I.up.at_ (I.observeAt o)) z),
  ∃ (r : I.RealizePt) (g : I.B.Run (I.observeAt o) (I.realizeAt r)) (k : A.Run z (I.up.at_ (I.realizeAt r))), S k ∧ I.up.run g = A.seq f k

/-- One bound on the way back for all runs, however long. -/
def ObservesWithin (I : Skew A C) (S : Test C) (cost : ∀ {x y}, C.Run x y → Nat) : Prop := ∃ K, I.Observes fun k => S k ∧ cost k ≤ K
def RealizesWithin (I : Skew A C) (S : Test A) (cost : ∀ {x y}, A.Run x y → Nat) : Prop := ∃ K, I.Realizes fun k => S k ∧ cost k ≤ K

theorem Observes.mono {I : Skew A C} {S T : Test C} (h : I.Observes S) (hst : ∀ {x y} (k : C.Run x y), S k → T k) : I.Observes T := fun r _ f =>
  let ⟨o, g, k, hk, e⟩ := h r f; ⟨o, g, k, hst k hk, e⟩

/-! ## A common future -/

/-- `m` lies ahead of both `u` and `l`. -/
structure Cospan (M : Comp) (u l : M.State) where
  m : M.State
  su : M.Run u m
  sl : M.Run l m

/-- `l` is ahead of `u`. -/
def companion {u l : M.State} (d : M.Run u l) : Cospan M u l := ⟨l, d, M.stay l⟩
/-- `u` is ahead of `l`. -/
def conjoint {u l : M.State} (d : M.Run l u) : Cospan M u l := ⟨u, M.stay u, d⟩

/-- The common future goes on as both sides do: what was owed and then the advance is what was run and then what is owed. -/
@[ext] structure Cell {u l u' l' : M.State} (c : Cospan M u l) (c' : Cospan M u' l') (f : M.Run u u') (g : M.Run l l') where
  go : M.Run c.m c'.m
  su : M.seq c.su go = M.seq f c'.su
  sl : M.seq c.sl go = M.seq g c'.sl

/-- **A round trip from `A` over `C` and back**: `u` owes `d` at the start, `l` owes `e` at the end. The cells are the proofs that
the upper run is what was owed, the lower run, and what is owed. -/
theorem cell_out {u l u' l' : M.State} (d : M.Run u l) (e : M.Run l' u') (f : M.Run u u') (g : M.Run l l') :
    Nonempty (Cell (companion d) (conjoint e) f g) ↔ M.seq (M.seq d g) e = f := by
  constructor
  · rintro ⟨go, h1, h2⟩
    have h1 : M.seq d go = f := h1.trans (M.seq_stay f)
    have h2 : go = M.seq g e := (M.stay_seq go).symm.trans h2
    exact (M.assoc d g e).trans ((congrArg (M.seq d) h2.symm).trans h1)
  · intro h
    exact ⟨⟨M.seq g e, by simp [companion, conjoint, ← h, M.assoc], by simp [companion, conjoint]⟩⟩

/-- The round trip from `C` over `A` and back. -/
theorem cell_back {u l u' l' : M.State} (d : M.Run l u) (e : M.Run u' l') (f : M.Run u u') (g : M.Run l l') :
    Nonempty (Cell (conjoint d) (companion e) f g) ↔ M.seq (M.seq d f) e = g := by
  constructor
  · rintro ⟨go, h1, h2⟩
    have h1 : go = M.seq f e := (M.stay_seq go).symm.trans h1
    have h2 : M.seq d go = g := h2.trans (M.seq_stay g)
    exact (M.assoc d f e).trans ((congrArg (M.seq d) h1.symm).trans h2)
  · intro h
    exact ⟨⟨M.seq f e, by simp [companion, conjoint], by simp [companion, conjoint, ← h, M.assoc]⟩⟩

/-- When `u` is behind at both ends, the two ways round a square. -/
theorem cell_along {u l u' l' : M.State} (d : M.Run u l) (e : M.Run u' l') (f : M.Run u u') (g : M.Run l l') :
    Nonempty (Cell (companion d) (companion e) f g) ↔ M.seq d g = M.seq f e := by
  constructor
  · rintro ⟨go, h1, h2⟩
    have h2 : go = g := (M.stay_seq go).symm.trans (h2.trans (M.seq_stay g))
    rw [← h2]; exact h1
  · intro h
    exact ⟨⟨g, by simpa [companion] using h, by simp [companion]⟩⟩

/-- Where a side is not behind, the cell is determined. -/
theorem cell_unique {u l u' l' : M.State} {d : M.Run u l} {c' : Cospan M u' l'} {f : M.Run u u'} {g : M.Run l l'}
    (a b : Cell (companion d) c' f g) : a = b := by
  have h := a.sl.trans b.sl.symm
  simp only [companion, Comp.stay_seq] at h
  exact Cell.ext h

/-! ## Composition -/

/-- A state of both bridges, and a future that their two accounts of `M` have in common. -/
structure Both (U : Skew A M) (L : Skew M C) where
  u : U.B.State
  l : L.B.State
  c : Cospan M (U.down.at_ u) (L.up.at_ l)

theorem Cell.heq {u l u' l' : M.State} {c : Cospan M u l} {c' : Cospan M u' l'} {f f' : M.Run u u'} {g g' : M.Run l l'} (hf : f = f') (hg : g = g')
    {a : Cell c c' f g} {b : Cell c c' f' g'} (h : a.go = b.go) : HEq a b := by subst hf; subst hg; exact heq_of_eq (Cell.ext h)

/-- A run of both bridges that takes the common future along. -/
@[ext] structure BothRun {U : Skew A M} {L : Skew M C} (x y : Both U L) where
  u : U.B.Run x.u y.u
  l : L.B.Run x.l y.l
  cell : Cell x.c y.c (U.down.run u) (L.up.run l)

/-- The comma category of the two inner legs over the diagonal of `M`. -/
def both (U : Skew A M) (L : Skew M C) : Comp where
  State := Both U L
  Run := BothRun
  stay x := ⟨U.B.stay _, L.B.stay _, M.stay _, by rw [U.down.run_stay, Comp.seq_stay, Comp.stay_seq], by rw [L.up.run_stay, Comp.seq_stay, Comp.stay_seq]⟩
  seq f g := ⟨U.B.seq f.u g.u, L.B.seq f.l g.l, M.seq f.cell.go g.cell.go,
    by rw [U.down.run_seq, ← M.assoc, f.cell.su, M.assoc, g.cell.su, M.assoc], by rw [L.up.run_seq, ← M.assoc, f.cell.sl, M.assoc, g.cell.sl, M.assoc]⟩
  stay_seq f := BothRun.ext (U.B.stay_seq _) (L.B.stay_seq _) (Cell.heq (by simp) (by simp) (M.stay_seq _))
  seq_stay f := BothRun.ext (U.B.seq_stay _) (L.B.seq_stay _) (Cell.heq (by simp) (by simp) (M.seq_stay _))
  assoc f g h := BothRun.ext (U.B.assoc _ _ _) (L.B.assoc _ _ _) (Cell.heq (by simp [Comp.assoc]) (by simp [Comp.assoc]) (M.assoc _ _ _))

/-- **`A` in `M` in `C`.** `toRealize`, `toObserve`: which advances in `M` may bridge the gap between the places where the two layers
can be entered, and between those where they can be asked. Neither layer is moved for the other. -/
def compose (U : Skew A M) (L : Skew M C) (toRealize toObserve : Test M) : Skew A C where
  B := both U L
  up := ⟨fun x => U.up.at_ x.u, fun f => U.up.run f.u, fun _ => U.up.run_stay _, fun _ _ => U.up.run_seq _ _⟩
  down := ⟨fun x => L.down.at_ x.l, fun f => L.down.run f.l, fun _ => L.down.run_stay _, fun _ _ => L.down.run_seq _ _⟩
  RealizePt := Σ (l : L.RealizePt) (u : U.RealizePt), { d : M.Run (U.down.at_ (U.realizeAt u)) (L.up.at_ (L.realizeAt l)) // toRealize d }
  ObservePt := Σ (l : L.ObservePt) (u : U.ObservePt), { d : M.Run (L.up.at_ (L.observeAt l)) (U.down.at_ (U.observeAt u)) // toObserve d }
  realizeAt := fun ⟨l, u, d⟩ => ⟨U.realizeAt u, L.realizeAt l, companion d.1⟩
  observeAt := fun ⟨l, u, d⟩ => ⟨U.observeAt u, L.observeAt l, conjoint d.1⟩

section
variable {U : Skew A M} {L : Skew M C} {tr to : Test M}

/-- **Observing composes.** The way back in `C` is the lower layer's own: what the upper one still needs stays in `M`, as slack. -/
theorem compose_observes {S : Test C} (hU : U.Observes to) (hL : L.Observes S) : (compose U L tr to).Observes S := by
  rintro ⟨rl, ru, d, hd⟩ z f
  obtain ⟨ol, gl, k, hk, e⟩ := hL rl f
  obtain ⟨ou, gu, k', hk', e'⟩ := hU ru (M.seq d (L.up.run gl))
  obtain ⟨c⟩ := (cell_out d k' (U.down.run gu) (L.up.run gl)).mpr e'.symm
  exact ⟨⟨ol, ou, k', hk'⟩, ⟨gu, gl, c⟩, k, hk, e⟩

theorem compose_realizes {S : Test A} (hU : U.Realizes S) (hL : L.Realizes tr) : (compose U L tr to).Realizes S := by
  rintro ⟨ol, ou, d, hd⟩ z f
  obtain ⟨ru, gu, k, hk, e⟩ := hU ou f
  obtain ⟨rl, gl, k', hk', e'⟩ := hL ol (M.seq d (U.down.run gu))
  obtain ⟨c⟩ := (cell_back d k' (U.down.run gu) (L.up.run gl)).mpr e'.symm
  exact ⟨⟨rl, ru, k', hk'⟩, ⟨gu, gl, c⟩, k, hk, e⟩

/-- The bound below is the bound of the whole. The one above bounds the slack in `M` that the observation points carry. -/
theorem compose_observesWithin {S : Test C} {costC : ∀ {x y}, C.Run x y → Nat} (hU : U.Observes to) (hL : L.ObservesWithin S costC) :
    (compose U L tr to).ObservesWithin S costC := let ⟨K, h⟩ := hL; ⟨K, compose_observes hU h⟩

theorem compose_realizesWithin {S : Test A} {costA : ∀ {x y}, A.Run x y → Nat} (hU : U.RealizesWithin S costA) (hL : L.Realizes tr) :
    (compose U L tr to).RealizesWithin S costA := let ⟨K, h⟩ := hU; ⟨K, compose_realizes h hL⟩
end

/-! ## Reading a run -/

/-- Every run of `C` between a place to start and one to look has a bridge run, chosen. -/
def Lifts (I : Skew A C) : Type := ∀ (r : I.RealizePt) (o : I.ObservePt) (f : C.Run (I.down.at_ (I.realizeAt r)) (I.down.at_ (I.observeAt o))),
  { g : I.B.Run (I.realizeAt r) (I.observeAt o) // I.down.run g = f }

/-- What the bridge says of a run of `C` depends on that run only. -/
def Agrees (I : Skew A C) : Prop := ∀ {r : I.RealizePt} {o : I.ObservePt} (g h : I.B.Run (I.realizeAt r) (I.observeAt o)),
  I.down.run g = I.down.run h → I.up.run g = I.up.run h

structure SplitInterprets (I : Skew A C) where
  lift : I.Lifts
  agrees : I.Agrees

/-- What a run of `C` did. -/
def SplitInterprets.read {I : Skew A C} (h : I.SplitInterprets) (r : I.RealizePt) (o : I.ObservePt) (f : C.Run (I.down.at_ (I.realizeAt r)) (I.down.at_ (I.observeAt o))) :
    A.Run (I.up.at_ (I.realizeAt r)) (I.up.at_ (I.observeAt o)) := I.up.run (h.lift r o f).1

def compose_splitInterprets {U : Skew A M} {L : Skew M C} {tr to : Test M} (hU : U.SplitInterprets) (hL : L.SplitInterprets) :
    (compose U L tr to).SplitInterprets where
  lift := fun ⟨rl, ru, d⟩ ⟨ol, ou, e⟩ f =>
    let gl := hL.lift rl ol f
    let gu := hU.lift ru ou (M.seq (M.seq d.1 (L.up.run gl.1)) e.1)
    ⟨⟨gu.1, gl.1, M.seq (L.up.run gl.1) e.1, by simp [compose, companion, conjoint, gu.2, M.assoc], by simp [compose, companion, conjoint]⟩, gl.2⟩
  agrees := by
    rintro ⟨rl, ru, d⟩ ⟨ol, ou, e⟩ g h eq
    refine hU.agrees g.u h.u ?_
    have hg := (cell_out d.1 e.1 _ _).mp ⟨g.cell⟩
    have hh := (cell_out d.1 e.1 _ _).mp ⟨h.cell⟩
    exact hg.symm.trans ((congrArg (fun t => M.seq (M.seq d.1 t) e.1) (hL.agrees g.l h.l eq)).trans hh)

/-! ## Getting somewhere -/

/-- What counts as progress. What was done before does not take it away. -/
structure Progress (A : Comp) where
  is : Test A
  before : ∀ {x y z} (f : A.Run x y) (g : A.Run y z), is g → is (A.seq f g)

/-- A run of `C` that is enough for `R` has a beginning that did `P`. -/
def BoundedLive (I : Skew A C) (P : Progress A) (R : Progress C) : Prop := ∀ (r : I.RealizePt) {z} (f : C.Run (I.down.at_ (I.realizeAt r)) z), R.is f →
  ∃ (y : I.B.State) (g : I.B.Run (I.realizeAt r) y) (e : C.Run (I.down.at_ y) z), f = C.seq (I.down.run g) e ∧ P.is (I.up.run g)

theorem compose_boundedLive {U : Skew A M} {L : Skew M C} {tr to : Test M} {P : Progress A} {Q : Progress M} {R : Progress C} (hU : U.BoundedLive P Q) (hL : L.BoundedLive Q R) :
    (compose U L tr to).BoundedLive P R := by
  rintro ⟨rl, ru, d, hd⟩ z f hf
  obtain ⟨v, g, e, he, hq⟩ := hL rl f hf
  obtain ⟨w, h, t, ht, hp⟩ := hU ru (M.seq d (L.up.run g)) (Q.before _ _ hq)
  obtain ⟨c⟩ := (cell_along d t (U.down.run h) (L.up.run g)).mpr ht
  exact ⟨⟨w, v, companion t⟩, ⟨h, g, c⟩, e, he, hp⟩

end Skew

/-! ## Going ahead of a request -/

/-- After `p` was run already, `f` is asked for: what is left of it, `g`, and what was done too much, `q`. -/
def Residual (A : Comp) (Q : Test A) {a x b : A.State} (p : A.Run a x) (f : A.Run a b) : Prop :=
  ∃ (y : A.State) (g : A.Run x y) (q : A.Run b y), Q q ∧ A.seq p g = A.seq f q

section Slack
variable {A C : Comp} {E : Type}

/-- Every request can still be honoured after an advance that passes `S`, to a point of the bridge. -/
def HasResiduals (I : Skew A C) (S Q : Test A) : Prop := ∀ (x : I.B.State) {a b} (p : A.Run a (I.up.at_ x)), S p → ∀ f : A.Run a b, Residual A Q p f

/-- `A` stands at `a`; the bridge has gone ahead by `p`. -/
structure Ahead (I : Skew A C) (S : Test A) where
  a : A.State
  x : I.B.State
  p : A.Run a (I.up.at_ x)
  ok : S p

/-- Every move of `A` is matched by `C` with the same effect, ahead by an advance that passes `S` before and after. -/
def Simulates (I : Skew A C) (S : Test A) (eA : Effect A E) (eC : ∀ {x y}, C.Run x y → E) : Prop :=
  ∀ (s : Ahead I S) {b} (f : A.Run s.a b), ∃ (t : Ahead I S) (g : C.Run (I.down.at_ s.x) (I.down.at_ t.x)), t.a = b ∧ eC g = eA.of f

/-- **Slack that nobody sees does no harm, if every request has a residual.** `K`: what the bridge needs to come to rest. -/
theorem simulate_after_silent_slack {I : Skew A C} {S Q K : Test A} {eA : Effect A E} {eC : ∀ {x y}, C.Run x y → E}
    (silent : ∀ {x y} (p : A.Run x y), S p → eA.of p = eA.none) (same : ∀ {x y} (g : I.B.Run x y), eC (I.down.run g) = eA.of (I.up.run g))
    (join : ∀ {x y z} (q : A.Run x y) (k : A.Run y z), Q q → K k → S (A.seq q k)) (res : HasResiduals I S Q)
    (real : ∀ (x : I.B.State) {z} (f : A.Run (I.up.at_ x) z), ∃ (y : I.B.State) (g : I.B.Run x y) (k : A.Run z (I.up.at_ y)), K k ∧ I.up.run g = A.seq f k) :
    Simulates I S eA eC := by
  rintro ⟨a, x, p, hp⟩ b f
  obtain ⟨y, g, q, hq, sq⟩ := res x p hp f
  obtain ⟨w, h, k, hk, e⟩ := real x g
  refine ⟨⟨b, w, A.seq q k, join q k hq hk⟩, I.down.run h, rfl, ?_⟩
  have h1 : A.seq p (I.up.run h) = A.seq f (A.seq q k) := by rw [e, ← A.assoc, sq, A.assoc]
  have h2 := congrArg eA.of h1
  rw [eA.of_seq, eA.of_seq, silent p hp, silent _ (join q k hq hk), eA.none_add, eA.add_none] at h2
  exact (same h).trans h2

end Slack

/-! ## Machines -/

/-- `n` steps of a partial function. -/
def iter {S : Type} (f : S → Option S) : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => (f s).bind (iter f n)

theorem iter_add {S : Type} (f : S → Option S) : ∀ (n k : Nat) (s : S), iter f (n + k) s = (iter f n s).bind (iter f k)
  | 0, k, s => by simp [iter]
  | n + 1, k, s => by
    rw [Nat.succ_add]
    show (f s).bind (iter f (n + k)) = ((f s).bind (iter f n)).bind (iter f k)
    cases h : f s with
    | none => rfl
    | some t => exact iter_add f n k t

/-- The runs of a deterministic machine. Two between the same states differ in their number of steps. -/
def runs {S : Type} (f : S → Option S) : Comp where
  State := S
  Run x y := { n : Nat // iter f n x = some y }
  stay _ := ⟨0, rfl⟩
  seq a b := ⟨a.1 + b.1, by rw [iter_add, a.2]; exact b.2⟩
  stay_seq a := Subtype.ext (Nat.zero_add _)
  seq_stay _ := rfl
  assoc _ _ _ := Subtype.ext (Nat.add_assoc _ _ _)

/-- The number of steps. -/
def steps {S : Type} (f : S → Option S) : Effect (runs f) Nat := ⟨0, (· + ·), Nat.zero_add, Nat.add_zero, fun a => a.1, fun _ _ => rfl⟩

/-- What is left of a run after some steps of it. -/
theorem iter_rest {S : Type} {f : S → Option S} {n m : Nat} {s x y : S} (hn : iter f n s = some x) (hm : iter f m s = some y) (h : n ≤ m) : iter f (m - n) x = some y := by
  have e : iter f (n + (m - n)) s = some y := by rw [Nat.add_sub_cancel' h]; exact hm
  rwa [iter_add, hn] at e

section Meeting
variable {S T : Type}

/-- **Two machines that meet again and again.** From where they have met, `g` in `s` and `h` in `t`, they meet again at a place where
one may look: after at least one step of `h` and at most `K`, unless `h` has stopped. -/
structure Meets (g : S → Option S) (h : T → Option T) (K : Nat) where
  met : S → T → Prop
  look : S → T → Prop
  look_met : ∀ {s t}, look s t → met s t
  next : ∀ {s t}, met s t → h t = none ∨ ∃ a b s' t', 1 ≤ b ∧ b ≤ K ∧ iter g a s = some s' ∧ iter h b t = some t' ∧ look s' t'

variable {g : S → Option S} {h : T → Option T} {K : Nat}

/-- The implementation: enter at the places `start`, look where one may. -/
def Meets.skew (W : Meets g h K) (start : S → T → Prop) (hs : ∀ {s t}, start s t → W.met s t) : Skew (runs g) (runs h) where
  B :=
    { State := { p : S × T // W.met p.1 p.2 }
      Run := fun x y => (runs g).Run x.1.1 y.1.1 × (runs h).Run x.1.2 y.1.2
      stay := fun x => ((runs g).stay _, (runs h).stay _)
      seq := fun a b => ((runs g).seq a.1 b.1, (runs h).seq a.2 b.2)
      stay_seq := fun _ => Prod.ext ((runs g).stay_seq _) ((runs h).stay_seq _)
      seq_stay := fun _ => Prod.ext ((runs g).seq_stay _) ((runs h).seq_stay _)
      assoc := fun _ _ _ => Prod.ext ((runs g).assoc _ _ _) ((runs h).assoc _ _ _) }
  up := ⟨fun x => x.1.1, fun a => a.1, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨fun x => x.1.2, fun a => a.2, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := { p : S × T // start p.1 p.2 }
  ObservePt := { p : S × T // W.look p.1 p.2 }
  realizeAt := fun p => ⟨p.1, hs p.2⟩
  observeAt := fun p => ⟨p.1, W.look_met p.2⟩

/-- However far `h` ran, less than `K` further steps take it to a place where one may look. -/
theorem Meets.reach (W : Meets g h K) : ∀ (n : Nat) {s t z}, W.met s t → iter h n t = some z → (n = 0 → W.look s t) →
    ∃ a b s' t', n ≤ b ∧ b - n < K + 1 ∧ (0 < n → b - n < K) ∧ iter g a s = some s' ∧ iter h b t = some t' ∧ W.look s' t' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s t z hm hz h0
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, 0, s, t, Nat.le_refl _, by omega, fun h => absurd h (by omega), rfl, rfl, h0 rfl⟩
    rcases W.next hm with hstop | ⟨a, b, s', t', h1, hK, ha, hb, hl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [iter, hstop] at hz; cases hz
    · by_cases hc : n ≤ b
      · exact ⟨a, b, s', t', hc, by omega, fun _ => by omega, ha, hb, hl⟩
      · have hz' := iter_rest hb hz (by omega)
        obtain ⟨a', b', s'', t'', k1, k2, k3, k4, k5, k6⟩ := ih (n - b) (by omega) (W.look_met hl) hz' (fun _ => hl)
        exact ⟨a + a', b + b', s'', t'', by omega, by omega, fun _ => by have := k3 (by omega); omega,
          by rw [iter_add, ha]; exact k4, by rw [iter_add, hb]; exact k5, k6⟩

/-- **Such a pair observes**, within `K` steps. -/
theorem Meets.observes (W : Meets g h K) {start : S → T → Prop} (hs : ∀ {s t}, start s t → W.look s t) :
    (W.skew start fun e => W.look_met (hs e)).Observes fun k => (steps h).of k ≤ K := by
  rintro ⟨⟨s, t⟩, hr⟩ z ⟨n, hn⟩
  obtain ⟨a, b, s', t', h1, h2, -, h4, h5, h6⟩ := W.reach n (W.look_met (hs hr)) hn (fun _ => hs hr)
  exact ⟨⟨(s', t'), h6⟩, (⟨a, h4⟩, ⟨b, h5⟩), ⟨b - n, iter_rest hn h5 h1⟩, by show b - n ≤ K; omega, Subtype.ext (by show b = n + (b - n); omega)⟩

end Meeting

/-! ## Past an input that has not been read -/

namespace Branch

/-- `ask`: an input is due. `zero`, `one`: it was read. `end_`: the answer is out. -/
inductive St where | ask | zero | one | end_
  deriving DecidableEq

/-- Reading shows nothing; the answers are 0 and 1. -/
inductive Go : St → St → List Nat → Prop where
  | stay (x : St) : Go x x []
  | read0 : Go .ask .zero []
  | read1 : Go .ask .one []
  | say0 : Go .zero .end_ [0]
  | say1 : Go .one .end_ [1]
  | all0 : Go .ask .end_ [0]
  | all1 : Go .ask .end_ [1]

theorem Go.seq {x y z : St} {a b : List Nat} (h : Go x y a) (k : Go y z b) : Go x z (a ++ b) := by
  cases h <;> cases k <;> first | exact .stay _ | exact .read0 | exact .read1 | exact .say0 | exact .say1 | exact .all0 | exact .all1

/-- Runs are what was said on the way. -/
def comp : Comp where
  State := St
  Run x y := { e : List Nat // Go x y e }
  stay x := ⟨[], .stay x⟩
  seq f g := ⟨f.1 ++ g.1, f.2.seq g.2⟩
  stay_seq _ := rfl
  seq_stay _ := Subtype.ext (List.append_nil _)
  assoc _ _ _ := Subtype.ext (List.append_assoc _ _ _)

def said : Effect comp (List Nat) := ⟨[], (· ++ ·), fun _ => rfl, List.append_nil, fun f => f.1, fun _ _ => rfl⟩
def Silent : Test comp := fun f => f.1 = []

/-- `comp` as its own implementation: one may enter and look everywhere. -/
def self : Skew comp comp :=
  { B := comp, up := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩, down := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩, RealizePt := St, ObservePt := St, realizeAt := id, observeAt := id }

/-- It can be asked at any time, at no cost. -/
theorem self_observes : self.Observes fun k => (k : comp.Run _ _).1 = [] := fun _ z f => ⟨z, f, comp.stay z, rfl, (comp.seq_stay f).symm⟩

def read0 : comp.Run .ask .zero := ⟨[], .read0⟩
def read1 : comp.Run .ask .one := ⟨[], .read1⟩

/-- Both inputs lead to `end_`, but not by the same run: whatever slack is allowed after the request, there is no residual. -/
theorem no_residual (Q : Test comp) : ¬ Residual comp Q read0 read1 := by
  rintro ⟨y, ⟨a, ha⟩, ⟨b, hb⟩, -, e⟩
  have e : a = b := congrArg Subtype.val e
  subst e
  cases ha <;> cases hb

/-- **Going ahead silently is not enough.** An implementation that is right, asked anywhere at no cost, and that has read a 0 where
the caller may still give a 1, matches no longer what the caller does, though nobody saw it read. -/
theorem no_simulation : ¬ Simulates self Silent said (fun f => (f : comp.Run _ _).1) := by
  intro h
  obtain ⟨⟨a, x, ⟨p, hp⟩, ok⟩, ⟨g, hg⟩, rfl, e⟩ := h ⟨.ask, .zero, read0, rfl⟩ (b := .one) read1
  have ok : p = [] := ok
  have e : g = [] := e
  subst ok; subst e
  have hp : Go .one x [] := hp
  have hg : Go .zero x [] := hg
  cases hp; cases hg

/-- Asked before the input is read it does: only the start with a promise fails. -/
theorem simulates_at_rest (x : St) {b : St} (f : comp.Run x b) : ∃ g : comp.Run x b, g.1 = f.1 := ⟨f, rfl⟩

end Branch

#trjitt_verify_axioms Skew.cell_out
#trjitt_verify_axioms Skew.cell_back
#trjitt_verify_axioms Skew.compose_observes
#trjitt_verify_axioms Skew.compose_realizes
#trjitt_verify_axioms Skew.compose_observesWithin
#trjitt_verify_axioms Skew.compose_splitInterprets
#trjitt_verify_axioms Skew.compose_boundedLive
#trjitt_verify_axioms simulate_after_silent_slack
#trjitt_verify_axioms Meets.observes
#trjitt_verify_axioms Branch.no_residual
#trjitt_verify_axioms Branch.no_simulation

end Trjitt.SkewSpan
