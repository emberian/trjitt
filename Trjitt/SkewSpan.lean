-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Decompile.KindHandover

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
* `stitchComp`, `Handover`, `Skew.stitchSkew`, `Skew.stitchToBase`: monotonic handover `F ▷ G` from a partial fast implementation
  `F` (after flushing bounded concrete slack to an observation cut-point) into a base implementation `G`, preserving effects already
  produced without duplication or loss, and establishing `ObservesWithin`, `Realizes`, `SplitInterprets`, and `BoundedLive` even when
  `F` alone covers only a prefix or hot subset of the program.
* `parallelComp`, `parallelSkew`, `selectiveObserve`, `FramedTurn`: parallel and framed skew stacking where components advance
  out-of-phase (opposite layers allowed to lead on different components) and selective per-component `Observe` barriers flush
  chosen footprints without stopping sibling in-flight components.
* `KindHandoverStitch`: concrete proved `stitchSkew` instance joining `KindHandover` (`HGraph` partial trace graphs with `.handover`
  cut-points) to `SlotSpecialize.resumeBase` (`PackedIrProg` resumption), instantiated on `DefiWitness.defiSwapProg`.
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

/-! ## Monotonic partial-implementation stitching (`F ▷ G`) -/

/-- A crossing run from `x` in `C₁` across handover edge `edge : Cross` into `y` in `C₂`. -/
structure CrossRun (C₁ C₂ : Comp) {Cross : Type} {src : Cross → C₁.State} {dst : Cross → C₂.State}
    (x : C₁.State) (y : C₂.State) where
  edge : Cross
  fst : C₁.Run x (src edge)
  snd : C₂.Run (dst edge) y

/-- Runs of the monotonic collage `C₁ ▷ C₂` across handover edges `c : Cross` from `src c` in `C₁` to `dst c` in `C₂`.
Once execution crosses into `C₂`, it never returns to `C₁`. -/
@[reducible] def StitchRun (C₁ C₂ : Comp) {Cross : Type} (src : Cross → C₁.State) (dst : Cross → C₂.State) :
    C₁.State ⊕ C₂.State → C₁.State ⊕ C₂.State → Type
  | .inl x, .inl y => C₁.Run x y
  | .inr x, .inr y => C₂.Run x y
  | .inl x, .inr y => @CrossRun C₁ C₂ Cross src dst x y
  | .inr _, .inl _ => PEmpty

/-- Stay in either half of `C₁ ▷ C₂`. -/
def stitchStay (C₁ C₂ : Comp) {Cross : Type} (src : Cross → C₁.State) (dst : Cross → C₂.State) :
    ∀ x : C₁.State ⊕ C₂.State, StitchRun C₁ C₂ src dst x x
  | .inl x => C₁.stay x
  | .inr y => C₂.stay y

/-- Sequential composition in `C₁ ▷ C₂`. -/
def stitchSeq (C₁ C₂ : Comp) {Cross : Type} (src : Cross → C₁.State) (dst : Cross → C₂.State) :
    ∀ {x y z : C₁.State ⊕ C₂.State},
      StitchRun C₁ C₂ src dst x y → StitchRun C₁ C₂ src dst y z → StitchRun C₁ C₂ src dst x z
  | .inl _, .inl _, .inl _, f, g => C₁.seq f g
  | .inl _, .inl _, .inr _, f, ⟨c, g₁, g₂⟩ => CrossRun.mk c (C₁.seq f g₁) g₂
  | .inl _, .inr _, .inr _, ⟨c, f₁, f₂⟩, g => CrossRun.mk c f₁ (C₂.seq f₂ g)
  | .inr _, .inr _, .inr _, f, g => C₂.seq f g
  | .inl _, .inr _, .inl _, _, g => PEmpty.elim g
  | .inr _, .inl _, _, f, _ => PEmpty.elim f

/-- The monotonic collage computation `C₁ ▷ C₂`. -/
abbrev stitchComp (C₁ C₂ : Comp) {Cross : Type} (src : Cross → C₁.State) (dst : Cross → C₂.State) : Comp where
  State := C₁.State ⊕ C₂.State
  Run := StitchRun C₁ C₂ src dst
  stay := stitchStay C₁ C₂ src dst
  seq := stitchSeq C₁ C₂ src dst
  stay_seq := by
    intro x y f
    cases x <;> cases y
    · exact C₁.stay_seq f
    · rcases f with ⟨c, f₁, f₂⟩
      exact congrArg (fun t => CrossRun.mk c t f₂) (C₁.stay_seq f₁)
    · exact PEmpty.elim f
    · exact C₂.stay_seq f
  seq_stay := by
    intro x y f
    cases x <;> cases y
    · exact C₁.seq_stay f
    · rcases f with ⟨c, f₁, f₂⟩
      exact congrArg (CrossRun.mk c f₁) (C₂.seq_stay f₂)
    · exact PEmpty.elim f
    · exact C₂.seq_stay f
  assoc := by
    intro w x y z f g h
    cases w <;> cases x <;> cases y <;> cases z
    · exact C₁.assoc f g h
    · rcases h with ⟨c, h₁, h₂⟩
      exact congrArg (fun t => CrossRun.mk c t h₂) (C₁.assoc f g h₁)
    · exact PEmpty.elim h
    · rcases g with ⟨c, g₁, g₂⟩; rfl
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · rcases f with ⟨c, f₁, f₂⟩
      exact congrArg (CrossRun.mk c f₁) (C₂.assoc f₂ g h)
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · exact C₂.assoc f g h

/-- Step cost on `stitchComp`, charging `crossCost c` when crossing handover edge `c`. -/
def stitchCost {C₁ C₂ : Comp} {Cross : Type} {src : Cross → C₁.State} {dst : Cross → C₂.State}
    (cost₁ : ∀ {x y}, C₁.Run x y → Nat) (cost₂ : ∀ {x y}, C₂.Run x y → Nat) (crossCost : Cross → Nat) :
    ∀ {x y : (stitchComp C₁ C₂ src dst).State}, (stitchComp C₁ C₂ src dst).Run x y → Nat
  | .inl _, .inl _, f => cost₁ f
  | .inr _, .inr _, g => cost₂ g
  | .inl _, .inr _, ⟨c, f₁, f₂⟩ => cost₁ f₁ + crossCost c + cost₂ f₂
  | .inr _, .inl _, f => PEmpty.elim f

/-- Test on `stitchComp` accepting admissible fast runs, admissible base runs, and crossings with admissible halves. -/
def stitchTest {C₁ C₂ : Comp} {Cross : Type} {src : Cross → C₁.State} {dst : Cross → C₂.State}
    (S₁ : Test C₁) (S₂ : Test C₂) (SC : Cross → Prop) : Test (stitchComp C₁ C₂ src dst)
  | .inl _, .inl _, f => S₁ f
  | .inr _, .inr _, g => S₂ g
  | .inl _, .inr _, ⟨c, f₁, f₂⟩ => S₁ f₁ ∧ SC c ∧ S₂ f₂
  | .inr _, .inl _, f => PEmpty.elim f

/-- Progress on `stitchComp`: achieved either while still in `C₁` (`R₁`) or after handing over to `C₂` (`R₂` on the `C₂` continuation). -/
def stitchProgress (C₁ C₂ : Comp) {Cross : Type} (src : Cross → C₁.State) (dst : Cross → C₂.State)
    (R₁ : Skew.Progress C₁) (R₂ : Skew.Progress C₂) : Skew.Progress (stitchComp C₁ C₂ src dst) where
  is := fun {x y} f =>
    match x, y, f with
    | .inl _, .inl _, f => R₁.is f
    | .inr _, .inr _, g => R₂.is g
    | .inl _, .inr _, ⟨_, _, f₂⟩ => R₂.is f₂
    | .inr _, .inl _, f => PEmpty.elim f
  before := by
    intro x y z f g hg
    cases x <;> cases y <;> cases z
    · exact R₁.before f g hg
    · rcases g with ⟨c, g₁, g₂⟩; exact hg
    · exact PEmpty.elim g
    · rcases f with ⟨c, f₁, f₂⟩; exact R₂.before f₂ g hg
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact R₂.before f g hg

/-- A handover interface from a fast partial implementation `F` to a base implementation `G` of the same abstract computation `A`.
Each crossing `c : Cross` connects an observation cut-point `src c` of `F` (reached after flushing fast-path slack) to a realization
entry `dst c` of `G`, related in `A` by `bridge c` (for state-exact handover, `A.stay _`). -/
structure Handover {A C₁ C₂ : Comp} (F : Skew A C₁) (G : Skew A C₂) where
  Cross : Type
  src : Cross → F.ObservePt
  dst : Cross → G.RealizePt
  bridge : ∀ c : Cross, A.Run (F.up.at_ (F.observeAt (src c))) (G.up.at_ (G.realizeAt (dst c)))

namespace Handover
variable {A C₁ C₂ : Comp} {F : Skew A C₁} {G : Skew A C₂}

/-- The stitched concrete computation `C₁ ▷_H C₂`. -/
abbrev concrete (H : Handover F G) : Comp :=
  stitchComp C₁ C₂ (fun c => F.down.at_ (F.observeAt (H.src c))) (fun c => G.down.at_ (G.realizeAt (H.dst c)))

/-- The stitched bridge `F.B ▷_H G.B`. -/
abbrev bridgeComp (H : Handover F G) : Comp :=
  stitchComp F.B G.B (fun c => F.observeAt (H.src c)) (fun c => G.realizeAt (H.dst c))

/-- Upper leg `(F.B ▷_H G.B) → A`, splicing `F.up`, `H.bridge`, and `G.up`. -/
def upLeg (H : Handover F G) : Leg H.bridgeComp A where
  at_
    | .inl x => F.up.at_ x
    | .inr y => G.up.at_ y
  run {x y} f :=
    match x, y, f with
    | .inl _, .inl _, f => F.up.run f
    | .inr _, .inr _, g => G.up.run g
    | .inl _, .inr _, ⟨c, g₁, g₂⟩ => A.seq (F.up.run g₁) (A.seq (H.bridge c) (G.up.run g₂))
    | .inr _, .inl _, f => PEmpty.elim f
  run_stay
    | .inl x => F.up.run_stay x
    | .inr y => G.up.run_stay y
  run_seq {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact F.up.run_seq f g
    · rcases g with ⟨c, g₁, g₂⟩
      change A.seq (F.up.run (F.B.seq f g₁)) (A.seq (H.bridge c) (G.up.run g₂)) =
        A.seq (F.up.run f) (A.seq (F.up.run g₁) (A.seq (H.bridge c) (G.up.run g₂)))
      rw [F.up.run_seq, A.assoc]
    · exact PEmpty.elim g
    · rcases f with ⟨c, f₁, f₂⟩
      change A.seq (F.up.run f₁) (A.seq (H.bridge c) (G.up.run (G.B.seq f₂ g))) =
        A.seq (A.seq (F.up.run f₁) (A.seq (H.bridge c) (G.up.run f₂))) (G.up.run g)
      rw [G.up.run_seq, ← A.assoc (H.bridge c), ← A.assoc (F.up.run f₁)]
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact G.up.run_seq f g

/-- Lower leg `(F.B ▷_H G.B) → (C₁ ▷_H C₂)`. -/
def downLeg (H : Handover F G) : Leg H.bridgeComp H.concrete where
  at_
    | .inl x => .inl (F.down.at_ x)
    | .inr y => .inr (G.down.at_ y)
  run {x y} f :=
    match x, y, f with
    | .inl _, .inl _, f => F.down.run f
    | .inr _, .inr _, g => G.down.run g
    | .inl _, .inr _, ⟨c, g₁, g₂⟩ => CrossRun.mk c (F.down.run g₁) (G.down.run g₂)
    | .inr _, .inl _, f => PEmpty.elim f
  run_stay
    | .inl x => F.down.run_stay x
    | .inr y => G.down.run_stay y
  run_seq {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact F.down.run_seq f g
    · rcases g with ⟨c, g₁, g₂⟩
      dsimp [stitchSeq]
      rw [F.down.run_seq]
    · exact PEmpty.elim g
    · rcases f with ⟨c, f₁, f₂⟩
      dsimp [stitchSeq]
      rw [G.down.run_seq]
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact G.down.run_seq f g

end Handover

namespace Skew
variable {A C₁ C₂ : Comp}

/-- **Monotonic partial-implementation stitching (`F ▷ G`).**
Enters in `F` where `F` has an entry or directly in `G`; observes in `F` before handover or in `G` after handover. -/
abbrev stitchSkew (F : Skew A C₁) (G : Skew A C₂) (H : Handover F G) : Skew A H.concrete where
  B := H.bridgeComp
  up := H.upLeg
  down := H.downLeg
  RealizePt := F.RealizePt ⊕ G.RealizePt
  ObservePt := F.ObservePt ⊕ G.ObservePt
  realizeAt
    | .inl r => .inl (F.realizeAt r)
    | .inr r => .inr (G.realizeAt r)
  observeAt
    | .inl o => .inl (F.observeAt o)
    | .inr o => .inr (G.observeAt o)

/-- **Flush-to-base stitching (`F ▷_base G`).**
Observation points live exclusively in `G`: any stop inside `F` flushes fast-path slack to a handover cut-point `H.src c`,
crosses immediately to `H.dst c` in `G`, and observes in `G`. -/
abbrev stitchToBase (F : Skew A C₁) (G : Skew A C₂) (H : Handover F G) : Skew A H.concrete where
  B := H.bridgeComp
  up := H.upLeg
  down := H.downLeg
  RealizePt := F.RealizePt ⊕ G.RealizePt
  ObservePt := G.ObservePt
  realizeAt
    | .inl r => .inl (F.realizeAt r)
    | .inr r => .inr (G.realizeAt r)
  observeAt o := .inr (G.observeAt o)

section StitchLaws
variable {F : Skew A C₁} {G : Skew A C₂} (H : Handover F G)

/-- **Split interpretability of `stitchSkew`.** Every concrete run—purely fast, purely base, or handed over mid-flight—has a
unique abstract reading determined solely by its concrete endpoints and transition. -/
def stitchSkew_splitInterprets (hF : F.SplitInterprets) (hG : G.SplitInterprets) :
    (stitchSkew F G H).SplitInterprets where
  lift := fun r o f =>
    match r, o, f with
    | .inl r₁, .inl o₁, f =>
      let g := hF.lift r₁ o₁ f
      ⟨g.1, g.2⟩
    | .inr r₂, .inr o₂, g =>
      let h := hG.lift r₂ o₂ g
      ⟨h.1, h.2⟩
    | .inl r₁, .inr o₂, ⟨c, f₁, f₂⟩ =>
      let g₁ := hF.lift r₁ (H.src c) f₁
      let g₂ := hG.lift (H.dst c) o₂ f₂
      ⟨CrossRun.mk c g₁.1 g₂.1, by dsimp [Handover.downLeg]; rw [g₁.2, g₂.2]⟩
    | .inr _, .inl _, f => PEmpty.elim f
  agrees := by
    intro r o g h eq
    cases r <;> cases o
    · exact hF.agrees g h eq
    · rcases g with ⟨c₁, g₁, g₂⟩
      rcases h with ⟨c₂, h₁, h₂⟩
      dsimp [Handover.downLeg] at eq
      have hc : c₁ = c₂ := congrArg CrossRun.edge eq
      subst hc
      injection eq with _ e₁ e₂
      dsimp [Handover.upLeg]
      rw [hF.agrees g₁ h₁ e₁, hG.agrees g₂ h₂ e₂]
    · exact PEmpty.elim g
    · exact hG.agrees g h eq

/-- Split interpretability when observing exclusively in `G` (`stitchToBase`). -/
def stitchToBase_splitInterprets (hF : F.SplitInterprets) (hG : G.SplitInterprets) :
    (stitchToBase F G H).SplitInterprets where
  lift := fun r o f =>
    match r, f with
    | .inr r₂, g =>
      let h := hG.lift r₂ o g
      ⟨h.1, h.2⟩
    | .inl r₁, ⟨c, f₁, f₂⟩ =>
      let g₁ := hF.lift r₁ (H.src c) f₁
      let g₂ := hG.lift (H.dst c) o f₂
      ⟨CrossRun.mk c g₁.1 g₂.1, by dsimp [Handover.downLeg]; rw [g₁.2, g₂.2]⟩
  agrees := by
    intro r o g h eq
    cases r
    · rcases g with ⟨c₁, g₁, g₂⟩
      rcases h with ⟨c₂, h₁, h₂⟩
      dsimp [Handover.downLeg] at eq
      have hc : c₁ = c₂ := congrArg CrossRun.edge eq
      subst hc
      injection eq with _ e₁ e₂
      dsimp [Handover.upLeg]
      rw [hF.agrees g₁ h₁ e₁, hG.agrees g₂ h₂ e₂]
    · exact hG.agrees g h eq

/-- **Switching neither duplicates nor loses effects (`stitchSkew_effect_conservation_sound`).**
Whenever handover links are effect-silent (`eA.of (H.bridge c) = eA.none`, in particular for state-exact handover `A.stay _`),
the abstract effect of a switched execution `CrossRun.mk c f₁ f₂` equals the exact monoid sum of the fast prefix effect up to `H.src c`
and the base continuation effect from `H.dst c` onward. -/
theorem stitchSkew_effect_conservation_sound {E : Type} (eA : Effect A E)
    (hF : F.SplitInterprets) (hG : G.SplitInterprets)
    (silent : ∀ c : H.Cross, eA.of (H.bridge c) = eA.none)
    (r₁ : F.RealizePt) (o₂ : G.ObservePt) (c : H.Cross)
    (f₁ : C₁.Run (F.down.at_ (F.realizeAt r₁)) (F.down.at_ (F.observeAt (H.src c))))
    (f₂ : C₂.Run (G.down.at_ (G.realizeAt (H.dst c))) (G.down.at_ (G.observeAt o₂))) :
    eA.of ((stitchSkew_splitInterprets H hF hG).read (.inl r₁) (.inr o₂) (CrossRun.mk c f₁ f₂)) =
      eA.add (eA.of (hF.read r₁ (H.src c) f₁)) (eA.of (hG.read (H.dst c) o₂ f₂)) := by
  change eA.of (A.seq (F.up.run (hF.lift r₁ (H.src c) f₁).1)
    (A.seq (H.bridge c) (G.up.run (hG.lift (H.dst c) o₂ f₂).1))) = _
  rw [eA.of_seq, eA.of_seq, silent c, eA.none_add]
  rfl

/-- **Observability of `stitchSkew`.** Before handover, `F` flushes its own slack; after handover (`CrossRun.mk c f₁ f₂`),
`F.Lifts` accounts for the completed fast prefix `f₁` while `G` flushes the in-flight base suffix `f₂`. -/
theorem stitchSkew_observes {S₁ : Test C₁} {S₂ : Test C₂} {SC : H.Cross → Prop}
    (hLF : F.Lifts) (hOF : F.Observes S₁) (hOG : G.Observes S₂) :
    (stitchSkew F G H).Observes (stitchTest S₁ S₂ SC) := by
  intro r z f
  cases r <;> cases z
  · rename_i r₁ z₁
    obtain ⟨o₁, g₁, k₁, hk₁, eq₁⟩ := hOF r₁ f
    exact ⟨.inl o₁, g₁, k₁, hk₁, eq₁⟩
  · rename_i r₁ z₂
    rcases f with ⟨c, f₁, f₂⟩
    let g₁ := hLF r₁ (H.src c) f₁
    obtain ⟨o₂, g₂, k₂, hk₂, eq₂⟩ := hOG (H.dst c) f₂
    refine ⟨.inr o₂, CrossRun.mk c g₁.1 g₂, k₂, hk₂, ?_⟩
    dsimp [Handover.downLeg, stitchSeq]
    rw [g₁.2, eq₂]
  · exact PEmpty.elim f
  · rename_i r₂ z₂
    obtain ⟨o₂, g₂, k₂, hk₂, eq₂⟩ := hOG r₂ f
    exact ⟨.inr o₂, g₂, k₂, hk₂, eq₂⟩

/-- **Bounded-slack observability of `stitchSkew`** (`max K₁ K₂` concrete flush bound). -/
theorem stitchSkew_observesWithin {S₁ : Test C₁} {S₂ : Test C₂} {SC : H.Cross → Prop}
    {cost₁ : ∀ {x y}, C₁.Run x y → Nat} {cost₂ : ∀ {x y}, C₂.Run x y → Nat} {crossCost : H.Cross → Nat}
    (hLF : F.Lifts) (hOF : F.ObservesWithin S₁ cost₁) (hOG : G.ObservesWithin S₂ cost₂) :
    (stitchSkew F G H).ObservesWithin (stitchTest S₁ S₂ SC) (stitchCost cost₁ cost₂ crossCost) := by
  obtain ⟨K₁, h₁⟩ := hOF
  obtain ⟨K₂, h₂⟩ := hOG
  refine ⟨max K₁ K₂, ?_⟩
  intro r z f
  cases r <;> cases z
  · rename_i r₁ z₁
    obtain ⟨o₁, g₁, k₁, ⟨hs₁, hc₁⟩, eq₁⟩ := h₁ r₁ f
    dsimp only at hc₁
    exact ⟨.inl o₁, g₁, k₁, ⟨hs₁, Nat.le_trans hc₁ (Nat.le_max_left K₁ K₂)⟩, eq₁⟩
  · rename_i r₁ z₂
    rcases f with ⟨c, f₁, f₂⟩
    let g₁ := hLF r₁ (H.src c) f₁
    obtain ⟨o₂, g₂, k₂, ⟨hs₂, hc₂⟩, eq₂⟩ := h₂ (H.dst c) f₂
    dsimp only at hc₂
    refine ⟨.inr o₂, CrossRun.mk c g₁.1 g₂, k₂, ⟨hs₂, Nat.le_trans hc₂ (Nat.le_max_right K₁ K₂)⟩, ?_⟩
    dsimp [Handover.downLeg, stitchSeq]
    rw [g₁.2, eq₂]
  · exact PEmpty.elim f
  · rename_i r₂ z₂
    obtain ⟨o₂, g₂, k₂, ⟨hs₂, hc₂⟩, eq₂⟩ := h₂ r₂ f
    dsimp only at hc₂
    exact ⟨.inr o₂, g₂, k₂, ⟨hs₂, Nat.le_trans hc₂ (Nat.le_max_right K₁ K₂)⟩, eq₂⟩

/-- **Flush-and-cross observability into `G` (`stitchToBase_observesWithin`).**
Even when internal fast cut-points are transient (only `G` has caller-visible observation points), if every fast observation
cut-point `o₁` has an admissible handover crossing `c` (`H.src c = o₁`, `SC c`, `crossCost c ≤ Kc`), then stopping anywhere
in `F` flushes fast slack `k₁` (`≤ K₁`), crosses `c` (`≤ Kc`), and flushes in `G` (`≤ K₂`) within `K₁ + Kc + K₂`. -/
theorem stitchToBase_observesWithin {S₁ : Test C₁} {S₂ : Test C₂} {SC : H.Cross → Prop}
    {cost₁ : ∀ {x y}, C₁.Run x y → Nat} {cost₂ : ∀ {x y}, C₂.Run x y → Nat} {crossCost : H.Cross → Nat}
    (Kc : Nat)
    (hCross : ∀ o₁ : F.ObservePt, ∃ c : H.Cross, H.src c = o₁ ∧ SC c ∧ crossCost c ≤ Kc)
    (hLF : F.Lifts) (hOF : F.ObservesWithin S₁ cost₁) (hOG : G.ObservesWithin S₂ cost₂) :
    (stitchToBase F G H).ObservesWithin (stitchTest S₁ S₂ SC) (stitchCost cost₁ cost₂ crossCost) := by
  obtain ⟨K₁, h₁⟩ := hOF
  obtain ⟨K₂, h₂⟩ := hOG
  refine ⟨K₁ + Kc + K₂, ?_⟩
  intro r z f
  cases r <;> cases z
  · rename_i r₁ z₁
    obtain ⟨o₁, g₁, k₁, ⟨hs₁, hc₁⟩, eq₁⟩ := h₁ r₁ f
    dsimp only at hc₁
    obtain ⟨c, hsrc, hsc, hcc⟩ := hCross o₁
    subst hsrc
    obtain ⟨o₂, g₂, k₂, ⟨hs₂, hc₂⟩, eq₂⟩ :=
      h₂ (H.dst c) (C₂.stay (G.down.at_ (G.realizeAt (H.dst c))))
    dsimp only at hc₂
    have eq₂' : G.down.run g₂ = k₂ := eq₂.trans (C₂.stay_seq k₂)
    refine ⟨o₂, CrossRun.mk c g₁ g₂, CrossRun.mk c k₁ k₂, ⟨⟨hs₁, hsc, hs₂⟩, ?_⟩, ?_⟩
    · change cost₁ k₁ + crossCost c + cost₂ k₂ ≤ K₁ + Kc + K₂
      omega
    · dsimp [Handover.downLeg, stitchSeq]
      rw [eq₁, eq₂']
  · rename_i r₁ z₂
    rcases f with ⟨c, f₁, f₂⟩
    let g₁ := hLF r₁ (H.src c) f₁
    obtain ⟨o₂, g₂, k₂, ⟨hs₂, hc₂⟩, eq₂⟩ := h₂ (H.dst c) f₂
    dsimp only at hc₂
    refine ⟨o₂, CrossRun.mk c g₁.1 g₂, k₂, ⟨hs₂, ?_⟩, ?_⟩
    · change cost₂ k₂ ≤ K₁ + Kc + K₂
      omega
    · dsimp [Handover.downLeg, stitchSeq]
      rw [g₁.2, eq₂]
  · exact PEmpty.elim f
  · rename_i r₂ z₂
    obtain ⟨o₂, g₂, k₂, ⟨hs₂, hc₂⟩, eq₂⟩ := h₂ r₂ f
    dsimp only at hc₂
    refine ⟨o₂, g₂, k₂, ⟨hs₂, ?_⟩, eq₂⟩
    change cost₂ k₂ ≤ K₁ + Kc + K₂
    omega

/-- **Realizability of `stitchSkew` when `F` is only partial (`stitchSkew_realizes_of_partial`).**
`F` need NOT satisfy `F.Realizes S`: at any fast observation point `o₁`, each abstract request `f` may either be realized in `F`
or handed over via some crossing `c` (`H.src c = o₁`) and realized from `H.dst c` in `G`. -/
theorem stitchSkew_realizes_of_partial {S : Test A}
    (hCoverF : ∀ (o₁ : F.ObservePt) {z} (f : A.Run (F.up.at_ (F.observeAt o₁)) z),
      (∃ (r₁ : F.RealizePt) (g₁ : F.B.Run (F.observeAt o₁) (F.realizeAt r₁))
         (k : A.Run z (F.up.at_ (F.realizeAt r₁))), S k ∧ F.up.run g₁ = A.seq f k) ∨
      (∃ (c : H.Cross) (hsrc : H.src c = o₁) (r₂ : G.RealizePt)
         (g₂ : G.B.Run (G.realizeAt (H.dst c)) (G.realizeAt r₂))
         (k : A.Run z (G.up.at_ (G.realizeAt r₂))),
         S k ∧ A.seq (hsrc ▸ H.bridge c) (G.up.run g₂) = A.seq f k))
    (hRG : G.Realizes S) :
    (stitchSkew F G H).Realizes S := by
  intro o z f
  cases o with
  | inl o₁ =>
    rcases hCoverF o₁ f with ⟨r₁, g₁, k, hk, eq⟩ | ⟨c, hsrc, r₂, g₂, k, hk, eq⟩
    · exact ⟨.inl r₁, g₁, k, hk, eq⟩
    · subst hsrc
      refine ⟨.inr r₂, CrossRun.mk c (F.B.stay (F.observeAt (H.src c))) g₂, k, hk, ?_⟩
      dsimp [Handover.upLeg]
      rw [F.up.run_stay, A.stay_seq]
      exact eq
  | inr o₂ =>
    obtain ⟨r₂, g₂, k, hk, eq⟩ := hRG o₂ f
    exact ⟨.inr r₂, g₂, k, hk, eq⟩

/-- **Bounded liveness of `stitchSkew` (`stitchSkew_boundedLive`).**
Even if `F` hands over after a short prefix `f₁` that has not yet achieved `R₁`, once the base continuation `f₂` achieves `R₂`,
the stitched execution has a bridge prefix whose abstract projection achieves `P`. -/
theorem stitchSkew_boundedLive {P : Progress A} {R₁ : Progress C₁} {R₂ : Progress C₂}
    (hLF : F.Lifts) (hBF : F.BoundedLive P R₁) (hBG : G.BoundedLive P R₂) :
    (stitchSkew F G H).BoundedLive P
      (stitchProgress C₁ C₂ (fun c => F.down.at_ (F.observeAt (H.src c)))
        (fun c => G.down.at_ (G.realizeAt (H.dst c))) R₁ R₂) := by
  intro r z f hf
  cases r <;> cases z
  · rename_i r₁ z₁
    obtain ⟨y₁, g₁, e₁, he₁, hp₁⟩ := hBF r₁ f hf
    exact ⟨.inl y₁, g₁, e₁, he₁, hp₁⟩
  · rename_i r₁ z₂
    rcases f with ⟨c, f₁, f₂⟩
    let g₁ := hLF r₁ (H.src c) f₁
    obtain ⟨y₂, g₂, e₂, he₂, hp₂⟩ := hBG (H.dst c) f₂ hf
    refine ⟨.inr y₂, CrossRun.mk c g₁.1 g₂, e₂, ?_, ?_⟩
    · dsimp [Handover.downLeg, stitchSeq]
      rw [g₁.2, ← he₂]
    · dsimp [Handover.upLeg]
      exact P.before _ _ (P.before _ _ hp₂)
  · exact PEmpty.elim f
  · rename_i r₂ z₂
    obtain ⟨y₂, g₂, e₂, he₂, hp₂⟩ := hBG r₂ f hf
    exact ⟨.inr y₂, g₂, e₂, he₂, hp₂⟩

end StitchLaws
end Skew

/-! ## Parallel and framed skew stacking (`parallelSkew`, `selectiveObserve`, `FramedTurn`) -/

/-- Indexed parallel product of computations. Components advance independently without global lockstep. -/
def parallelComp {ι : Type} (X : ι → Comp) : Comp where
  State := ∀ i : ι, (X i).State
  Run x y := ∀ i : ι, (X i).Run (x i) (y i)
  stay x i := (X i).stay (x i)
  seq f g i := (X i).seq (f i) (g i)
  stay_seq f := funext fun i => (X i).stay_seq (f i)
  seq_stay f := funext fun i => (X i).seq_stay (f i)
  assoc f g h := funext fun i => (X i).assoc (f i) (g i) (h i)

/-- Pointwise condition on parallel runs. -/
def pointwiseTest {ι : Type} (X : ι → Comp) (S : ∀ i, Test (X i)) : Test (parallelComp X) :=
  fun f => ∀ i, S i (f i)

/-- Pointwise functorial leg between parallel products. -/
def parallelLeg {ι : Type} {X Y : ι → Comp} (F : ∀ i, Leg (X i) (Y i)) : Leg (parallelComp X) (parallelComp Y) where
  at_ x i := (F i).at_ (x i)
  run f i := (F i).run (f i)
  run_stay x := funext fun i => (F i).run_stay (x i)
  run_seq f g := funext fun i => (F i).run_seq (f i) (g i)

/-- **Indexed parallel skew product (`parallelSkew`).** -/
def parallelSkew {ι : Type} {A C : ι → Comp} (I : ∀ i, Skew (A i) (C i)) :
    Skew (parallelComp A) (parallelComp C) where
  B := parallelComp fun i => (I i).B
  up := parallelLeg fun i => (I i).up
  down := parallelLeg fun i => (I i).down
  RealizePt := ∀ i, (I i).RealizePt
  ObservePt := ∀ i, (I i).ObservePt
  realizeAt r i := (I i).realizeAt (r i)
  observeAt o i := (I i).observeAt (o i)

section ParallelLaws
variable {ι : Type} {A M C : ι → Comp}

/-- Pointwise observability lifts to `parallelSkew`. -/
theorem parallelSkew_observes {I : ∀ i, Skew (A i) (C i)} {S : ∀ i, Test (C i)}
    (h : ∀ i, (I i).Observes (S i)) :
    (parallelSkew I).Observes (pointwiseTest C S) := by
  intro r z f
  let o : ∀ i, (I i).ObservePt := fun i => Classical.choose (h i (r i) (f i))
  have ho := fun i => Classical.choose_spec (h i (r i) (f i))
  let g : ∀ i, (I i).B.Run ((I i).realizeAt (r i)) ((I i).observeAt (o i)) :=
    fun i => Classical.choose (ho i)
  have hg := fun i => Classical.choose_spec (ho i)
  let k : ∀ i, (C i).Run (z i) ((I i).down.at_ ((I i).observeAt (o i))) :=
    fun i => Classical.choose (hg i)
  have hk := fun i => Classical.choose_spec (hg i)
  exact ⟨o, g, k, fun i => (hk i).1, funext fun i => (hk i).2⟩

/-- Pointwise realizability lifts to `parallelSkew`. -/
theorem parallelSkew_realizes {I : ∀ i, Skew (A i) (C i)} {S : ∀ i, Test (A i)}
    (h : ∀ i, (I i).Realizes (S i)) :
    (parallelSkew I).Realizes (pointwiseTest A S) := by
  intro o z f
  let r : ∀ i, (I i).RealizePt := fun i => Classical.choose (h i (o i) (f i))
  have hr := fun i => Classical.choose_spec (h i (o i) (f i))
  let g : ∀ i, (I i).B.Run ((I i).observeAt (o i)) ((I i).realizeAt (r i)) :=
    fun i => Classical.choose (hr i)
  have hg := fun i => Classical.choose_spec (hr i)
  let k : ∀ i, (A i).Run (z i) ((I i).up.at_ ((I i).realizeAt (r i))) :=
    fun i => Classical.choose (hg i)
  have hk := fun i => Classical.choose_spec (hg i)
  exact ⟨r, g, k, fun i => (hk i).1, funext fun i => (hk i).2⟩

/-- Pointwise split interpretability lifts to `parallelSkew`. -/
def parallelSkew_splitInterprets {I : ∀ i, Skew (A i) (C i)}
    (h : ∀ i, (I i).SplitInterprets) :
    (parallelSkew I).SplitInterprets where
  lift r o f :=
    ⟨fun i => ((h i).lift (r i) (o i) (f i)).1,
     funext fun i => ((h i).lift (r i) (o i) (f i)).2⟩
  agrees g₁ g₂ eq :=
    funext fun i => (h i).agrees (g₁ i) (g₂ i) (congrFun eq i)

/-- **Vertical stacking commutes with parallel products (forward bridge leg).**
Even when `U i` leads `L i` on component `i` while `L j` leads `U j` on component `j`, pairing common futures componentwise
maps `(Skew.compose (parallelSkew U) (parallelSkew L) ...).B` isomorphically onto `(parallelSkew (fun i => Skew.compose (U i) (L i) ...)).B`. -/
def stackToParallelLeg (U : ∀ i, Skew (A i) (M i)) (L : ∀ i, Skew (M i) (C i)) :
    Leg (Skew.both (parallelSkew U) (parallelSkew L))
        (parallelComp fun i => Skew.both (U i) (L i)) where
  at_ x i := ⟨x.u i, x.l i, ⟨x.c.m i, x.c.su i, x.c.sl i⟩⟩
  run f i := ⟨f.u i, f.l i, ⟨f.cell.go i, congrFun f.cell.su i, congrFun f.cell.sl i⟩⟩
  run_stay _ := rfl
  run_seq _ _ := rfl

/-- **Vertical stacking commutes with parallel products (inverse bridge leg).** -/
def parallelToStackLeg (U : ∀ i, Skew (A i) (M i)) (L : ∀ i, Skew (M i) (C i)) :
    Leg (parallelComp fun i => Skew.both (U i) (L i))
        (Skew.both (parallelSkew U) (parallelSkew L)) where
  at_ x := ⟨fun i => (x i).u, fun i => (x i).l, ⟨fun i => (x i).c.m, fun i => (x i).c.su, fun i => (x i).c.sl⟩⟩
  run f := ⟨fun i => (f i).u, fun i => (f i).l,
    ⟨fun i => (f i).cell.go, funext fun i => (f i).cell.su, funext fun i => (f i).cell.sl⟩⟩
  run_stay _ := rfl
  run_seq _ _ := rfl

theorem stackToParallel_left_inv (U : ∀ i, Skew (A i) (M i)) (L : ∀ i, Skew (M i) (C i))
    (x : (Skew.both (parallelSkew U) (parallelSkew L)).State) :
    (parallelToStackLeg U L).at_ ((stackToParallelLeg U L).at_ x) = x := by
  rcases x with ⟨u, l, ⟨m, su, sl⟩⟩
  rfl

theorem stackToParallel_right_inv (U : ∀ i, Skew (A i) (M i)) (L : ∀ i, Skew (M i) (C i))
    (y : (parallelComp fun i => Skew.both (U i) (L i)).State) :
    (stackToParallelLeg U L).at_ ((parallelToStackLeg U L).at_ y) = y := by
  funext i
  show (⟨(y i).u, (y i).l, ⟨(y i).c.m, (y i).c.su, (y i).c.sl⟩⟩ : Skew.Both (U i) (L i)) = y i
  cases y i with
  | mk u l c =>
    cases c
    rfl

/-- Per-component outcome of a selective `Observe` barrier flush: selected components (`true`) reach an observation point
with an accounting bridge run, while unselected sibling components (`false`) stay at `z` with `C.stay z`. -/
inductive ComponentFlushed {A₀ C₀ : Comp} (I : Skew A₀ C₀) (S : Test C₀)
    (r : I.RealizePt) {z : C₀.State} (f : C₀.Run (I.down.at_ (I.realizeAt r)) z) :
    Bool → ∀ z' : C₀.State, C₀.Run z z' → Prop
  | selected (o : I.ObservePt) (g : I.B.Run (I.realizeAt r) (I.observeAt o))
      (k : C₀.Run z (I.down.at_ (I.observeAt o))) :
      S k → I.down.run g = C₀.seq f k →
      ComponentFlushed I S r f true (I.down.at_ (I.observeAt o)) k
  | idle :
      ComponentFlushed I S r f false z (C₀.stay z)

/-- **Selective per-component `Observe` barrier flush (`selectiveObserve`).**
Flushes ONLY the selected components (`sel i = true`) to observation points, while every unselected sibling component
(`sel i = false`) performs the identity transition `(C i).stay (z i)` without pausing or synchronizing. -/
theorem selectiveObserve {I : ∀ i, Skew (A i) (C i)} {S : ∀ i, Test (C i)}
    (sel : ι → Bool)
    (hObs : ∀ i, sel i = true → (I i).Observes (S i))
    (r : ∀ i, (I i).RealizePt) {z : ∀ i, (C i).State}
    (f : ∀ i, (C i).Run ((I i).down.at_ ((I i).realizeAt (r i))) (z i)) :
    ∃ (z' : ∀ i, (C i).State) (k : ∀ i, (C i).Run (z i) (z' i)),
      ∀ i, ComponentFlushed (I i) (S i) (r i) (f i) (sel i) (z' i) (k i) := by
  have h1 : ∀ i, ∃ (zi : (C i).State) (ki : (C i).Run (z i) zi),
      ComponentFlushed (I i) (S i) (r i) (f i) (sel i) zi ki := by
    intro i
    cases hs : sel i with
    | true =>
      obtain ⟨o, g, ki, hki, eqg⟩ := hObs i hs (r i) (f i)
      exact ⟨(I i).down.at_ ((I i).observeAt o), ki, .selected o g ki hki eqg⟩
    | false =>
      exact ⟨z i, (C i).stay (z i), .idle⟩
  let z' : ∀ i, (C i).State := fun i => Classical.choose (h1 i)
  have hz' := fun i => Classical.choose_spec (h1 i)
  let k : ∀ i, (C i).Run (z i) (z' i) := fun i => Classical.choose (hz' i)
  have hk := fun i => Classical.choose_spec (hz' i)
  exact ⟨z', k, hk⟩

theorem ComponentFlushed.cost_le {A₀ C₀ : Comp} {I : Skew A₀ C₀} {S : Test C₀}
    {cost₀ : ∀ {x y}, C₀.Run x y → Nat} {K : Nat}
    {r : I.RealizePt} {z w : C₀.State} {f : C₀.Run (I.down.at_ (I.realizeAt r)) z}
    {b : Bool} {m : C₀.Run z w}
    (h : ComponentFlushed I (fun k => S k ∧ cost₀ k ≤ K) r f b w m)
    (h0 : ∀ x, cost₀ (C₀.stay x) = 0) :
    cost₀ m ≤ K ∧ (b = false → cost₀ m = 0) ∧ ComponentFlushed I S r f b w m := by
  cases h with
  | selected o g ki hk eqg => exact ⟨hk.2, (fun hb => by cases hb), ComponentFlushed.selected o g ki hk.1 eqg⟩
  | idle => exact ⟨by rw [h0]; exact Nat.zero_le K, fun _ => h0 z, ComponentFlushed.idle⟩

/-- **Bounded-cost selective `Observe` barrier flush (`selectiveObserveWithin`).**
Selected components reach an observation point within `K` steps; unselected sibling components incur `0` steps (`stay`). -/
theorem selectiveObserveWithin {I : ∀ i, Skew (A i) (C i)} {S : ∀ i, Test (C i)}
    {cost : ∀ i {x y}, (C i).Run x y → Nat} {K : Nat}
    (sel : ι → Bool)
    (hObs : ∀ i, sel i = true → (I i).Observes (fun k => S i k ∧ cost i k ≤ K))
    (hStayZero : ∀ i (x : (C i).State), cost i ((C i).stay x) = 0)
    (r : ∀ i, (I i).RealizePt) {z : ∀ i, (C i).State}
    (f : ∀ i, (C i).Run ((I i).down.at_ ((I i).realizeAt (r i))) (z i)) :
    ∃ (z' : ∀ i, (C i).State) (k : ∀ i, (C i).Run (z i) (z' i)),
      (∀ i, cost i (k i) ≤ K) ∧
      (∀ i, sel i = false → cost i (k i) = 0) ∧
      (∀ i, ComponentFlushed (I i) (S i) (r i) (f i) (sel i) (z' i) (k i)) := by
  obtain ⟨z', k, hfl⟩ := selectiveObserve sel hObs r f
  exact ⟨z', k,
    fun i => ((hfl i).cost_le (hStayZero i)).1,
    fun i hfalse => ((hfl i).cost_le (hStayZero i)).2.1 hfalse,
    fun i => ((hfl i).cost_le (hStayZero i)).2.2⟩

end ParallelLaws

/-! ## Framed / balance-room-commuting fold onto a shared state -/

section FramedWorld
variable {World Op Out : Type} (stepWorld : Op → World → Option (World × Out))

/-- Sequential replay of `ops` over a shared `World`. -/
def replayWorld : List Op → World → Option (World × List Out)
  | [], w => some (w, [])
  | op :: ops, w =>
    (stepWorld op w).bind fun (w₁, out) =>
      (replayWorld ops w₁).map fun (w₂, outs) => (w₂, out :: outs)

/-- A policy specifies what a tile checks. Its law is proved once for all
admitted snapshot, early result, live world and committed result tuples. -/
structure RebasePolicy where
  checked : Op → World → World → World → World → Out → Prop
  sound : ∀ {op snap early live post out}, stepWorld op snap = some (early, out) →
    checked op snap early live post out → stepWorld op live = some (post, out)

/-- The index records the actual snapshot, or `none` for an in-turn rerun. -/
inductive FramedTurn (policy : RebasePolicy stepWorld) (op : Op) (w : World) :
    Option World → World → Out → Prop
  | rebased {snap early post : World} {out : Out} :
      stepWorld op snap = some (early, out) →
      policy.checked op snap early w post out →
      FramedTurn policy op w (some snap) post out
  | inTurn {post : World} {out : Out} :
      stepWorld op w = some (post, out) →
      FramedTurn policy op w none post out

/-- Every decision in the supplied schedule must be justified, in order. -/
inductive FramedCourse (policy : RebasePolicy stepWorld) :
    List (Option World) → List Op → World → World → List Out → Prop
  | nil (w : World) : FramedCourse policy [] [] w w []
  | cons {op : Op} {ops : List Op} {w w₁ w₂ : World} {out : Out} {outs : List Out}
      {mode : Option World} {modes : List (Option World)} :
      FramedTurn stepWorld policy op w mode w₁ out →
      FramedCourse policy modes ops w₁ w₂ outs →
      FramedCourse policy (mode :: modes) (op :: ops) w w₂ (out :: outs)

/-- Replay for a fixed schedule, including its speculative decisions.
Only in-turn reruns require a live execution as evidence. -/
theorem framedReplay_sound {policy : RebasePolicy stepWorld} {modes : List (Option World)}
    {ops : List Op} {w w' : World} {outs : List Out}
    (h : FramedCourse stepWorld policy modes ops w w' outs) :
    replayWorld stepWorld ops w = some (w', outs) := by
  induction h with
  | nil _ => rfl
  | cons ht _ ih =>
    cases ht with
    | rebased he checked => simp [replayWorld, policy.sound he checked, ih]
    | inTurn hcur => simp [replayWorld, hcur, ih]

namespace PairFrame

def step (n : Nat) (w : Nat × Nat) := some ((w.1 + n, w.2), w.1)

def policy : RebasePolicy step where
  checked _ snap early live post _ := snap.1 = live.1 ∧ post = (early.1, live.2)
  sound := by
    intro n snap early live post out run valid
    cases run
    obtain ⟨he, rfl⟩ := valid
    simp [step, he]

/-- An independent write to the second cell survives a speculative add
to the first. A stale first cell cannot be passed off as this rebase. -/
theorem rebase_after_disjoint_write :
    FramedCourse step policy [some (2, 0)] [3] (2, 7) (5, 7) [2] ∧
    replayWorld step [3] (2, 7) = some ((5, 7), [2]) ∧
    ¬ FramedCourse step policy [some (1, 0)] [3] (2, 7) (5, 7) [2] := by
  have h : FramedCourse step policy [some (2, 0)] [3] (2, 7) (5, 7) [2] :=
    .cons (.rebased (early := (5, 0)) rfl ⟨rfl, rfl⟩) (.nil _)
  refine ⟨h, framedReplay_sound step h, ?_⟩
  intro bad
  cases bad with
  | cons turn _ =>
    cases turn with
    | rebased _ ok => exact absurd ok.1 (by decide)

end PairFrame

end FramedWorld

/-! ## Concrete proved `stitchSkew` instance: `KindHandover` (`HGraph`) `▷` `SlotSpecialize.resumeBase` -/

namespace KindHandoverStitch

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Ir.SlotSpecialize
open Trjitt.Decompile.Kind

/-- Single-step partial transition of an sBPF program `P` on `VmState ⊕ (ExitCode × VmState)`. -/
def sbpfPhaseStep (P : VerifiedProgram) (sys : SyscallHandler) :
    (VmState ⊕ (ExitCode × VmState)) → Option (VmState ⊕ (ExitCode × VmState))
  | .inl s => some <| match stepInsn P sys s with
    | .cont t => .inl t
    | .halt c z => .inr (c, z)
  | .inr _ => none

theorem steps_to_iter {P : VerifiedProgram} {sys : SyscallHandler} :
    ∀ {k : Nat} {p q : VmState}, Steps P sys k p q →
      iter (sbpfPhaseStep P sys) k (.inl p) = some (.inl q)
  | 0, _, _, .nil _ => rfl
  | k + 1, _, _, .cons hs hrest => by
    simp only [iter, sbpfPhaseStep, hs, Option.bind_some]
    exact steps_to_iter hrest

theorem steps_halt_to_iter {P : VerifiedProgram} {sys : SyscallHandler}
    {k : Nat} {p q z : VmState} {c : ExitCode}
    (hsteps : Steps P sys k p q) (hhalt : stepInsn P sys q = .halt c z) :
    iter (sbpfPhaseStep P sys) (k + 1) (.inl p) = some (.inr (c, z)) := by
  rw [iter_add, steps_to_iter hsteps]
  simp [iter, sbpfPhaseStep, hhalt]

/-- States of the partial `HGraph` fast machine: either at initial entry `VmState` or evaluated to an `HOutcome`. -/
inductive KindFastState where
  | entry (p : VmState)
  | evaluated (p : VmState) (out : HOutcome)

/-- Runs of the partial `HGraph` fast machine: stay, or evaluate `hrun` in one graph pass (`cost = 1` graph evaluation,
    `0` steps at `.handover` flush). Notice that `.evaluated p (.handover hs)` has NO outgoing non-trivial transitions inside
    `kindFastComp` — cold tails MUST cross into `packedResumeComp` via `stitchSkew`! -/
inductive KindFastRun (ver : Version) (sys : SyscallHandler) (G : HGraph) (f n : Nat) :
    KindFastState → KindFastState → Type
  | stay (x : KindFastState) : KindFastRun ver sys G f n x x
  | eval (p : VmState) (out : HOutcome) :
      hrun ver sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId = some out →
      out.unitsOk →
      KindFastRun ver sys G f n (.entry p) (.evaluated p out)

def KindFastRun.seq {ver : Version} {sys : SyscallHandler} {G : HGraph} {f n : Nat} :
    ∀ {x y z : KindFastState},
      KindFastRun ver sys G f n x y → KindFastRun ver sys G f n y z → KindFastRun ver sys G f n x z
  | _, _, _, .stay _, g => g
  | _, _, _, .eval p out h ho, .stay _ => .eval p out h ho

theorem KindFastRun.seq_stay_eq {ver : Version} {sys : SyscallHandler} {G : HGraph} {f n : Nat}
    {x y : KindFastState} (g : KindFastRun ver sys G f n x y) :
    g.seq (.stay y) = g := by
  cases g <;> rfl

theorem KindFastRun.assoc_eq {ver : Version} {sys : SyscallHandler} {G : HGraph} {f n : Nat}
    {w x y z : KindFastState}
    (a : KindFastRun ver sys G f n w x) (b : KindFastRun ver sys G f n x y) (c : KindFastRun ver sys G f n y z) :
    (a.seq b).seq c = a.seq (b.seq c) := by
  cases a <;> cases b <;> cases c <;> rfl

abbrev kindFastComp (ver : Version) (sys : SyscallHandler) (G : HGraph) (f n : Nat) : Comp where
  State := KindFastState
  Run := KindFastRun ver sys G f n
  stay := .stay
  seq := KindFastRun.seq
  stay_seq _ := rfl
  seq_stay := KindFastRun.seq_stay_eq
  assoc := KindFastRun.assoc_eq

/-- Bridge states for `kindFastSkew`, pairing each concrete `KindFastState` with its exact sBPF state. -/
inductive KindFastBridgeState (P : VerifiedProgram) (L : Lims) where
  | entry (p : VmState) (hp : Starts P L p) (hcu : 0 ≤ p.cu.toInt)
  | done (p z : VmState) (o : Outcome)
      (hm : z.getReg 0 = o.r0 ∧ z.cu.toUInt64 = o.units ∧ SameAccounts z.mem o.mem)
  | handover (p q : VmState) (hs : HandoverState) (hlt : hs.pc < P.numSlots) (hm : MatchesHandover q hs)

def KindFastBridgeState.toAbstract {P : VerifiedProgram} {L : Lims} :
    KindFastBridgeState P L → VmState ⊕ (ExitCode × VmState)
  | .entry p _ _ => .inl p
  | .done _ z _ _ => .inr (.ok, z)
  | .handover _ q _ _ _ => .inl q

def KindFastBridgeState.toConcrete {P : VerifiedProgram} {L : Lims} :
    KindFastBridgeState P L → KindFastState
  | .entry p _ _ => .entry p
  | .done p _ o _ => .evaluated p (.done o)
  | .handover p _ hs _ _ => .evaluated p (.handover hs)

abbrev kindFastBridge (P : VerifiedProgram) (L : Lims) (sys : SyscallHandler) (G : HGraph) (f n : Nat) : Comp where
  State := KindFastBridgeState P L
  Run x y := (runs (sbpfPhaseStep P sys)).Run x.toAbstract y.toAbstract ×
             KindFastRun P.version sys G f n x.toConcrete y.toConcrete
  stay x := ((runs (sbpfPhaseStep P sys)).stay _, .stay _)
  seq a b := ((runs (sbpfPhaseStep P sys)).seq a.1 b.1, a.2.seq b.2)
  stay_seq a := Prod.ext ((runs (sbpfPhaseStep P sys)).stay_seq a.1) rfl
  seq_stay a := Prod.ext ((runs (sbpfPhaseStep P sys)).seq_stay a.1) (KindFastRun.seq_stay_eq a.2)
  assoc a b c := Prod.ext ((runs (sbpfPhaseStep P sys)).assoc a.1 b.1 c.1)
    (KindFastRun.assoc_eq a.2 b.2 c.2)

/-- The partial `HGraph` fast implementation `F : Skew (runs (sbpfPhaseStep P sys)) (kindFastComp ...)`. -/
abbrev kindFastSkew (P : VerifiedProgram) (L : Lims) (sys : SyscallHandler) (G : HGraph) (f n : Nat) :
    Skew (runs (sbpfPhaseStep P sys)) (kindFastComp P.version sys G f n) where
  B := kindFastBridge P L sys G f n
  up := ⟨KindFastBridgeState.toAbstract, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨KindFastBridgeState.toConcrete, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := { p : VmState // Starts P L p ∧ 0 ≤ p.cu.toInt }
  ObservePt := { s : KindFastBridgeState P L //
    match s with | .entry _ _ _ => False | .done _ _ _ _ => True | .handover _ _ _ _ _ => True }
  realizeAt r := .entry r.1 r.2.1 r.2.2
  observeAt o := o.1

/-- Base continuation `Skew` implementation over `runs (sbpfPhaseStep P sys)` (paired with
    `SlotSpecialize.resumeBase (liftVerifiedProgram P)` operational agreement). -/
abbrev sbpfBaseSkew (P : VerifiedProgram) (sys : SyscallHandler) :
    Skew (runs (sbpfPhaseStep P sys)) (runs (sbpfPhaseStep P sys)) where
  B := runs (sbpfPhaseStep P sys)
  up := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := { p : VmState × HandoverState // p.2.pc < P.numSlots ∧ MatchesHandover p.1 p.2 }
  ObservePt := VmState ⊕ (ExitCode × VmState)
  realizeAt r := .inl r.1.1
  observeAt o := o

/-- Handover interface `kindFastSkew ▷ sbpfBaseSkew`: crosses at every `.handover` cut-point with `0` abstract slack (`stay`). -/
abbrev kindHandoverInterface (P : VerifiedProgram) (L : Lims) (sys : SyscallHandler) (G : HGraph) (f n : Nat) :
    Handover (kindFastSkew P L sys G f n) (sbpfBaseSkew P sys) where
  Cross := { s : VmState × VmState × HandoverState //
    s.2.2.pc < P.numSlots ∧ MatchesHandover s.2.1 s.2.2 }
  src c := ⟨.handover c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2, trivial⟩
  dst c := ⟨(c.1.2.1, c.1.2.2), c.2⟩
  bridge c := (runs (sbpfPhaseStep P sys)).stay (.inl c.1.2.1)

/-- The stitched `KindHandover ▷ SlotSpecResume` `Skew` implementation. -/
def kindStitchedSkew (P : VerifiedProgram) (L : Lims) (sys : SyscallHandler) (G : HGraph) (f n : Nat) :
    Skew (runs (sbpfPhaseStep P sys)) (kindHandoverInterface P L sys G f n).concrete :=
  Skew.stitchSkew (kindFastSkew P L sys G f n) (sbpfBaseSkew P sys)
    (kindHandoverInterface P L sys G f n)

/-- **End-to-end proved `KindHandover` + `SlotSpecialize.resumeBase` stitched execution (`kindHandover_stitch_sound`).**
From any valid entry state `p`, whenever `hrun` reaches `.handover hs`, the fast prefix crosses cleanly via
`kindHandoverInterface` to `q` (`MatchesHandover q hs`), the total sBPF step count is conserved without duplication or loss,
and resuming the compiled `PackedIrProg` image `resumeBase (liftVerifiedProgram P) hs.pc` at `q` for any fuel `e` is
`OutcomeObsEq` to running `P` from `p` for `k + e` steps. -/
theorem kindHandover_stitch_sound {P : VerifiedProgram} {L : Lims} {S : CallSpec} {sys : SyscallHandler}
    (hS : Obeys sys S) {G : HGraph} {A : Array KSt} {F_bound : Nat}
    (hC : FollowsH P L S G A F_bound)
    (hlift : LiftExact P)
    (hag : ∀ i, i < (liftVerifiedProgram P).numSlots →
      DirectEntries.agrees (liftVerifiedProgram P) i = true)
    {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * F_bound < 2 ^ 62) (hcu : 0 ≤ p.cu.toInt)
    {hs : HandoverState}
    (hh : hrun P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId =
      some (.handover hs)) :
    ∃ (c : (kindHandoverInterface P L sys G f n).Cross)
      (gFast : (kindFastSkew P L sys G f n).B.Run
        ((kindFastSkew P L sys G f n).realizeAt ⟨p, hp, hcu⟩)
        ((kindFastSkew P L sys G f n).observeAt ((kindHandoverInterface P L sys G f n).src c))),
      c.1.1 = p ∧ c.1.2.2 = hs ∧
      ∀ (e : Nat),
        OutcomeObsEq
          (packedSemantics.runFuel (resumeBase (liftVerifiedProgram P) hs.pc) sys e c.1.2.1)
          (runFuel P sys (gFast.1.1 + e) p) := by
  obtain ⟨k, q, hsteps, hlt, hmatch, hobs⟩ :=
    handover_packed_resume_sound hS hC hlift hag hp hf hcu hh
  let c : (kindHandoverInterface P L sys G f n).Cross := ⟨(p, q, hs), hlt, hmatch⟩
  let gFast : (kindFastSkew P L sys G f n).B.Run
      ((kindFastSkew P L sys G f n).realizeAt ⟨p, hp, hcu⟩)
      ((kindFastSkew P L sys G f n).observeAt ((kindHandoverInterface P L sys G f n).src c)) :=
    (⟨k, steps_to_iter hsteps⟩, KindFastRun.eval p (.handover hs) hh trivial)
  exact ⟨c, gFast, rfl, rfl, hobs⟩

/-- **Concrete `DefiWitness.defiSwapProg` instantiation of `kindHandover_stitch_sound` (`defiSwap_stitch_sound`).**
On any cold-branch call (`r2 ≠ 0`), `defiGraph` executes the 4-instruction shared validation/fee prefix (`pc 0..3`) and
crosses at `pc_cut = 7` via `kindHandoverInterface` with exact remaining compute units `cu - 4` and staged balance `bal + 1`. -/
theorem defiSwap_stitch_sound {sys : SyscallHandler} {m m' : GuestMem} {r2 cu bal : UInt64}
    (hS : Obeys sys DefiWitness.defiCallSpec)
    (hp : Starts DefiWitness.defiSwapProg DefiWitness.defiLims
      { regs := #[0, 0x400000000, r2, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
        pc := 0, cu := cu.toInt64, frames := #[], mem := m })
    (hcu0 : 0 ≤ cu.toInt64.toInt)
    (hr2 : r2 ≠ 0)
    (hload : m.load .b8 0x400000000 = some bal)
    (hstore : m.store .b8 0x400000000 (bal + 1) = some m')
    (hcu4 : (cu + (0 - 4)).toNat < 2 ^ 63) :
    let p0 : VmState :=
      { regs := #[0, 0x400000000, r2, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
        pc := 0, cu := cu.toInt64, frames := #[], mem := m }
    ∃ (c : (kindHandoverInterface DefiWitness.defiSwapProg DefiWitness.defiLims sys
              DefiWitness.defiGraph 4 2).Cross)
      (gFast : (kindFastSkew DefiWitness.defiSwapProg DefiWitness.defiLims sys
              DefiWitness.defiGraph 4 2).B.Run
        ((kindFastSkew DefiWitness.defiSwapProg DefiWitness.defiLims sys
              DefiWitness.defiGraph 4 2).realizeAt ⟨p0, hp, hcu0⟩)
        ((kindFastSkew DefiWitness.defiSwapProg DefiWitness.defiLims sys
              DefiWitness.defiGraph 4 2).observeAt
          ((kindHandoverInterface DefiWitness.defiSwapProg DefiWitness.defiLims sys
              DefiWitness.defiGraph 4 2).src c))),
      c.1.2.2.pc = 7 ∧ c.1.2.2.units = cu + (0 - 4) ∧ c.1.2.2.mem = m' ∧
      ∀ e, runFuel DefiWitness.defiSwapProg sys (gFast.1.1 + e) p0 =
           runFuel DefiWitness.defiSwapProg sys e c.1.2.1 := by
  intro p0
  have hh0 := DefiWitness.defiSwap_cold_handover (sys := sys) hr2 hload hstore hcu4
  have hregs2 : p0.regs[2]! = r2 := rfl
  have hcuU : p0.cu.toUInt64 = cu := by
    show cu.toInt64.toUInt64 = cu
    apply UInt64.toBitVec_inj.mp; rfl
  have hh : hrun DefiWitness.defiSwapProg.version sys DefiWitness.defiGraph 4 2 0
      #[p0.regs[2]!, p0.cu.toUInt64] p0.mem p0.returnData p0.returnProgramId =
      some (.handover ⟨7, #[0, 0x400000000, r2, bal + 1, 0, 0, 0, 0, 0, 0, 0x200001000],
        cu + (0 - 4), m', ByteArray.empty, ByteArray.empty⟩) := by
    rw [hregs2, hcuU]; exact hh0
  obtain ⟨k, q, hsteps, hlt, hmatch, hcont⟩ :=
    DefiWitness.defiSwap_follows.sound hS hp (by decide) hcu0 hh trivial
  let hs : HandoverState :=
    ⟨7, #[0, 0x400000000, r2, bal + 1, 0, 0, 0, 0, 0, 0, 0x200001000],
     cu + (0 - 4), m', ByteArray.empty, ByteArray.empty⟩
  let c : (kindHandoverInterface DefiWitness.defiSwapProg DefiWitness.defiLims sys
      DefiWitness.defiGraph 4 2).Cross := ⟨(p0, q, hs), hlt, hmatch⟩
  let gFast : (kindFastSkew DefiWitness.defiSwapProg DefiWitness.defiLims sys
      DefiWitness.defiGraph 4 2).B.Run
      ((kindFastSkew DefiWitness.defiSwapProg DefiWitness.defiLims sys
          DefiWitness.defiGraph 4 2).realizeAt ⟨p0, hp, hcu0⟩)
      ((kindFastSkew DefiWitness.defiSwapProg DefiWitness.defiLims sys
          DefiWitness.defiGraph 4 2).observeAt
        ((kindHandoverInterface DefiWitness.defiSwapProg DefiWitness.defiLims sys
            DefiWitness.defiGraph 4 2).src c)) :=
    (⟨k, steps_to_iter hsteps⟩, KindFastRun.eval p0 (.handover hs) hh trivial)
  exact ⟨c, gFast, rfl, rfl, rfl, hcont⟩

end KindHandoverStitch

#trjitt_verify_axioms Skew.stitchSkew_splitInterprets
#trjitt_verify_axioms Skew.stitchToBase_splitInterprets
#trjitt_verify_axioms Skew.stitchSkew_effect_conservation_sound
#trjitt_verify_axioms Skew.stitchSkew_observes
#trjitt_verify_axioms Skew.stitchSkew_observesWithin
#trjitt_verify_axioms Skew.stitchToBase_observesWithin
#trjitt_verify_axioms Skew.stitchSkew_realizes_of_partial
#trjitt_verify_axioms Skew.stitchSkew_boundedLive
#trjitt_verify_axioms parallelSkew_observes
#trjitt_verify_axioms parallelSkew_realizes
#trjitt_verify_axioms parallelSkew_splitInterprets
#trjitt_verify_axioms stackToParallel_left_inv
#trjitt_verify_axioms stackToParallel_right_inv
#trjitt_verify_axioms selectiveObserve
#trjitt_verify_axioms selectiveObserveWithin
#trjitt_verify_axioms framedReplay_sound
#trjitt_verify_axioms PairFrame.rebase_after_disjoint_write
#trjitt_verify_axioms KindHandoverStitch.kindHandover_stitch_sound
#trjitt_verify_axioms KindHandoverStitch.defiSwap_stitch_sound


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
