import Trjitt.AxiomGate

/-!
# Replacing a running program's code

The protocol of `cabi_invoke`, `cabi_gen_acquire`, `cabi_gen_release`, `cabi_publish_gen` and `cabi_bg_execute_job` in
`ffi/lean_svm_jit_cabi.c`, for one handle and any number of threads. Every atomic operation of the C is one step here, and the
steps of all threads interleave in any order.

* A thread that calls the program loads the pointer to the current version. A last version it runs at once. For any other it
  raises the version's reader count, unless the closing bit is set; then it loads again.
* A background thread that has compiled a better version exchanges the pointer, then sets the old version's closing bit. If no
  reader is counted it unmaps the old code, otherwise the last reader to leave hands the code over for unmapping.
* `tier->promo_state` lets one job per handle exist at a time (`Stage`). A request may be dropped, a compilation may fail, and
  each takes as long as it likes.

A load may return **any** version that was ever published, not only the current one, so nothing here depends on how soon a store
becomes visible to other threads. The reader count is a natural number; the C has 62 bits for it.

`Reach.runs_mapped`: code that a thread executes is mapped, whatever the others do. `Reach.unmaps_le_one`, `Reach.handed_over`: a
version is unmapped at most once, and one that is closed and has no readers is unmapped or handed over. `Reach.served`: every call
that came back ran a version that was compiled for this handle.
-/

set_option autoImplicit false

namespace Trjitt.Tiered

/-- One version of the code: `CabiGen`. -/
structure Gen (C : Type) where
  code    : C
  /-- `is_final` -/
  final   : Bool
  /-- `pin_state`, bits 0 to 61 -/
  pins    : Nat
  /-- `pin_state`, bit 62 -/
  closing : Bool
  /-- Somebody holds it to unmap it: the publisher, or the list of the background threads. -/
  due     : Bool
  /-- How often its code has been unmapped. -/
  unmaps  : Nat
  /-- The threads `pins` counts. The C does not have this. -/
  holders : List Nat

/-- A version nobody has seen. -/
def Gen.fresh {C : Type} (c : C) (final : Bool) : Gen C := ⟨c, final, 0, false, false, 0, []⟩

/-- Where a thread is in a call `r` of the program. -/
inductive Caller (R : Type) where
  | idle
  /-- About to load the pointer. -/
  | looking (r : R)
  /-- Has loaded a version that is not the last one and is not counted yet. -/
  | holds (r : R) (g : Nat)
  /-- Executes the version. -/
  | running (r : R) (g : Nat)

/-- The one compilation job a handle can have: `promo_state`, and how far `cabi_publish_gen` is. -/
inductive Stage where
  | rest
  /-- Requested, queued or compiling; `full` is the last pipeline. -/
  | busy (full : Bool)
  /-- The pointer is exchanged; the old version's closing bit is not set yet. -/
  | swapped (final : Bool) (old : Option Nat)
  | closed (final : Bool)
  | done

structure State (C R : Type) where
  count  : Nat
  /-- The versions `0 .. count-1`. -/
  gens   : Nat → Gen C
  /-- `active_gen` -/
  active : Option Nat
  stage  : Stage
  who    : Nat → Caller R
  /-- The calls that came back, and the code they ran. `none`: there was none yet, and the caller interprets the program itself. -/
  log    : List (R × Option C)

/-- `f` with the value `x` at `i`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

@[simp, grind =] theorem upd_apply {α : Type} (f : Nat → α) (i j : Nat) (x : α) : upd f i x j = if j = i then x else f j := rfl

section
variable {C R : Type}

/-- The version after thread `t` was counted. -/
def Gen.enter (G : Gen C) (t : Nat) : Gen C := { G with pins := G.pins + 1, holders := t :: G.holders }

/-- The version after thread `t` was counted out. The last one to leave a closed version hands it over. -/
def Gen.leave (G : Gen C) (t : Nat) : Gen C :=
  if G.final then G else { G with pins := G.pins - 1, holders := G.holders.erase t, due := G.due || (G.closing && G.pins == 1) }

/-- The version after its closing bit was set. The publisher unmaps it itself if nobody is counted. -/
def Gen.close (G : Gen C) : Gen C := { G with closing := true, due := G.due || G.pins == 0 }

def Gen.unmap (G : Gen C) : Gen C := { G with due := false, unmaps := G.unmaps + 1 }

/-- One atomic operation of one thread. `Made` says which code the compiler returns for this handle. -/
inductive Step (Made : C → Prop) (s : State C R) : State C R → Prop where
  | call (t : Nat) (r : R) : s.who t = .idle → Step Made s { s with who := upd s.who t (.looking r) }
  /-- No version yet. -/
  | absent (t : Nat) (r : R) : s.who t = .looking r → Step Made s { s with who := upd s.who t .idle, log := (r, none) :: s.log }
  /-- The load. A last version is not counted. -/
  | load (t : Nat) (r : R) (g : Nat) : s.who t = .looking r → g < s.count →
      Step Made s { s with who := upd s.who t (if (s.gens g).final then .running r g else .holds r g) }
  /-- The compare-and-swap that raises the count while the closing bit is clear. -/
  | pin (t : Nat) (r : R) (g : Nat) : s.who t = .holds r g → (s.gens g).closing = false →
      Step Made s { s with who := upd s.who t (.running r g), gens := upd s.gens g ((s.gens g).enter t) }
  | retry (t : Nat) (r : R) (g : Nat) : s.who t = .holds r g → (s.gens g).closing = true →
      Step Made s { s with who := upd s.who t (.looking r) }
  | leave (t : Nat) (r : R) (g : Nat) : s.who t = .running r g →
      Step Made s { s with who := upd s.who t .idle, gens := upd s.gens g ((s.gens g).leave t), log := (r, some (s.gens g).code) :: s.log }
  /-- Some caller wins the compare-and-swap on `promo_state`. -/
  | request (full : Bool) : s.stage = .rest → Step Made s { s with stage := .busy full }
  /-- The queue was full. -/
  | drop (full : Bool) : s.stage = .busy full → Step Made s { s with stage := .rest }
  | fail (full : Bool) : s.stage = .busy full → Step Made s { s with stage := .done }
  /-- The exchange of the pointer. What the last pipeline returns is a last version. -/
  | swap (full final : Bool) (c : C) : s.stage = .busy full → (full = true → final = true) → Made c →
      Step Made s { s with count := s.count + 1, gens := upd s.gens s.count (.fresh c final), active := some s.count, stage := .swapped final s.active }
  | close (final : Bool) (old : Nat) : s.stage = .swapped final (some old) →
      Step Made s { s with gens := upd s.gens old (s.gens old).close, stage := .closed final }
  | first (final : Bool) : s.stage = .swapped final none → Step Made s { s with stage := .closed final }
  | settle : s.stage = .closed false → Step Made s { s with stage := .rest }
  /-- After a last version, or when the handle was given up. -/
  | finish (final : Bool) : s.stage = .closed final → Step Made s { s with stage := .done }
  | unmap (g : Nat) : g < s.count → (s.gens g).due = true → Step Made s { s with gens := upd s.gens g (s.gens g).unmap }

/-- A new handle: no version yet (`TRJITT_HOST_FLAG_ASYNC`), a first version to be replaced (`tiered`), or a last one (every other mode). -/
structure Init (Made : C → Prop) (s : State C R) : Prop where
  who   : ∀ t, s.who t = .idle
  log   : s.log = []
  start : (s.count = 0 ∧ s.active = none ∧ s.stage = .rest) ∨
    ∃ c final, Made c ∧ s.count = 1 ∧ s.gens 0 = .fresh c final ∧ s.active = some 0 ∧ s.stage = if final then .done else .rest

inductive Reach (Made : C → Prop) : State C R → Prop where
  | init {s : State C R} : Init Made s → Reach Made s
  | step {s t : State C R} : Reach Made s → Step Made s t → Reach Made t

/-- What holds of version `g`. -/
structure GenOk (Made : C → Prop) (who : Nat → Caller R) (g : Nat) (G : Gen C) : Prop where
  made  : Made G.code
  pins  : G.pins = G.holders.length
  nodup : G.holders.Nodup
  mem   : ∀ t, t ∈ G.holders ↔ G.final = false ∧ ∃ r, who t = .running r g
  last  : G.final = true → G.closing = false
  ends  : G.unmaps + G.due.toNat = if G.closing = true ∧ G.pins = 0 then 1 else 0

structure Inv (Made : C → Prop) (s : State C R) : Prop where
  gen    : ∀ g, g < s.count → GenOk Made s.who g (s.gens g)
  active : ∀ g, s.active = some g → g < s.count ∧ (s.gens g).closing = false
  /-- Once the last version is out, no job can exist. -/
  last   : ∀ g, s.active = some g → (s.gens g).final = true → s.stage = .done ∨ s.stage = .closed true ∨ ∃ o, s.stage = .swapped true o
  old    : ∀ f o, s.stage = .swapped f (some o) → o < s.count ∧ (s.gens o).final = false ∧ (s.gens o).closing = false ∧ s.active ≠ some o
  fin    : ∀ f o, s.stage = .swapped f o → ∀ g, s.active = some g → (s.gens g).final = f
  finc   : s.stage = .closed false → ∀ g, s.active = some g → (s.gens g).final = false
  holds  : ∀ t r g, s.who t = .holds r g → g < s.count ∧ (s.gens g).final = false
  runs   : ∀ t r g, s.who t = .running r g → g < s.count
  log    : ∀ e ∈ s.log, ∀ c, e.2 = some c → Made c

theorem GenOk.fresh {Made : C → Prop} {who : Nat → Caller R} {g : Nat} {c : C} {final : Bool} (h : Made c) (hw : ∀ t r, who t ≠ .running r g) :
    GenOk Made who g (.fresh c final) :=
  ⟨h, rfl, .nil, fun t => by simp [Gen.fresh, hw], fun _ => rfl, by simp [Gen.fresh]⟩

/-- A thread that neither was nor is in version `g` does not matter to it. -/
theorem GenOk.other {Made : C → Prop} {who : Nat → Caller R} {g : Nat} {G : Gen C} (h : GenOk Made who g G) {t : Nat} {x : Caller R}
    (h0 : ∀ r, who t ≠ .running r g) (h1 : ∀ r, x ≠ .running r g) : GenOk Made (upd who t x) g G := by
  refine ⟨h.made, h.pins, h.nodup, fun u => ?_, h.last, h.ends⟩
  rw [h.mem u]
  by_cases hu : u = t
  · subst hu; simp [h0, h1]
  · simp [hu]

/-- Threads in a last version are not counted. -/
theorem GenOk.uncounted {Made : C → Prop} {who : Nat → Caller R} {g : Nat} {G : Gen C} (h : GenOk Made who g G) (hf : G.final = true) (who' : Nat → Caller R) :
    GenOk Made who' g G := by
  refine ⟨h.made, h.pins, h.nodup, fun u => ?_, h.last, h.ends⟩
  rw [h.mem u, hf]; simp

theorem GenOk.enter {Made : C → Prop} {who : Nat → Caller R} {g : Nat} {G : Gen C} (h : GenOk Made who g G) {t : Nat} {r : R} (hf : G.final = false)
    (hc : G.closing = false) (h0 : ∀ r, who t ≠ .running r g) : GenOk Made (upd who t (.running r g)) g (G.enter t) := by
  have hn : t ∉ G.holders := fun hm => by obtain ⟨-, r, hr⟩ := (h.mem t).mp hm; exact h0 r hr
  refine ⟨h.made, by simp [Gen.enter, h.pins], List.nodup_cons.mpr ⟨hn, h.nodup⟩, fun u => ?_, h.last, ?_⟩
  · show u ∈ t :: G.holders ↔ _
    rw [List.mem_cons, h.mem u]
    by_cases hu : u = t
    · subst hu; simp [Gen.enter, hf]
    · simp [Gen.enter, hu]
  · have := h.ends
    simpa [Gen.enter, hc] using this

theorem GenOk.leave {Made : C → Prop} {who : Nat → Caller R} {g : Nat} {G : Gen C} (h : GenOk Made who g G) {t : Nat} {r : R} (ht : who t = .running r g) :
    GenOk Made (upd who t .idle) g (G.leave t) := by
  by_cases hf : G.final = true
  · rw [Gen.leave, ite_eq_left hf]; exact h.uncounted hf _
  have hf' : G.final = false := by simpa using hf
  have hm : t ∈ G.holders := (h.mem t).mpr ⟨hf', r, ht⟩
  have hlen := List.length_erase_of_mem hm
  have hpos := List.length_pos_of_mem hm
  rw [Gen.leave, ite_eq_right hf]
  refine ⟨h.made, by simp only; rw [hlen, h.pins], h.nodup.erase t, fun u => ?_, h.last, ?_⟩
  · show u ∈ G.holders.erase t ↔ _
    rw [h.nodup.mem_erase_iff, h.mem u]
    by_cases hu : u = t
    · subst hu; simp
    · simp [hu]
  · have e := h.ends
    have hp := h.pins
    have hne : G.pins ≠ 0 := by omega
    simp only [hne, and_false, ↓reduceIte] at e
    have e1 : G.unmaps = 0 := by omega
    have e2 : G.due = false := by cases hd : G.due <;> simp [hd] at e ⊢
    cases hc : G.closing
    · simp [e1, e2]
    · by_cases h1 : G.pins = 1
      · simp [e1, e2, h1]
      · have : ¬ G.pins - 1 = 0 := by omega
        simp [e1, e2, h1, this]

theorem GenOk.close {Made : C → Prop} {who : Nat → Caller R} {g : Nat} {G : Gen C} (h : GenOk Made who g G) (hf : G.final = false) (hc : G.closing = false) :
    GenOk Made who g G.close := by
  refine ⟨h.made, h.pins, h.nodup, h.mem, fun e => ?_, ?_⟩
  · rw [show G.close.final = G.final from rfl, hf] at e; cases e
  · have e := h.ends
    simp only [hc, Bool.false_eq_true, false_and, ↓reduceIte] at e
    have e1 : G.unmaps = 0 := by omega
    have e2 : G.due = false := by cases hd : G.due <;> simp [hd] at e ⊢
    by_cases h0 : G.pins = 0 <;> simp [Gen.close, e1, e2, h0]

theorem GenOk.unmap {Made : C → Prop} {who : Nat → Caller R} {g : Nat} {G : Gen C} (h : GenOk Made who g G) (hd : G.due = true) : GenOk Made who g G.unmap := by
  refine ⟨h.made, h.pins, h.nodup, h.mem, h.last, ?_⟩
  have e := h.ends
  rw [hd] at e
  exact e

theorem Inv.init {Made : C → Prop} {s : State C R} (h : Init Made s) : Inv Made s := by
  obtain ⟨hw, hl, h | ⟨c, final, hc, h1, h2, h3, h4⟩⟩ := h
  · obtain ⟨h1, h2, h3⟩ := h
    constructor <;> simp [h1, h2, h3, hw, hl]
  · refine ⟨fun g hg => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain rfl : g = 0 := by omega
      rw [h2]; exact .fresh hc fun t r => by rw [hw]; simp
    all_goals cases final <;> simp_all [Gen.fresh]

theorem Inv.step {Made : C → Prop} {s t : State C R} (h : Inv Made s) (st : Step Made s t) : Inv Made t := by
  obtain ⟨hgen, hact, hlast, hold, hfin, hfinc, hholds, hruns, hlog⟩ := h
  cases st with
  | call t r ht =>
    refine ⟨fun g hg => (hgen g hg).other (by simp [ht]) (by simp), hact, hlast, hold, hfin, hfinc, ?_, ?_, hlog⟩ <;> grind
  | absent t r ht =>
    refine ⟨fun g hg => (hgen g hg).other (by simp [ht]) (by simp), hact, hlast, hold, hfin, hfinc, ?_, ?_, ?_⟩ <;> grind
  | load t r g ht hg =>
    refine ⟨fun g' hg' => ?_, hact, hlast, hold, hfin, hfinc, ?_, ?_, hlog⟩
    · by_cases hf : (s.gens g).final = true
      · by_cases e : g' = g
        · subst e; exact (hgen g' hg').uncounted hf _
        · exact (hgen g' hg').other (by simp [ht]) (by simp [hf]; omega)
      · exact (hgen g' hg').other (by simp [ht]) (by simp [hf])
    all_goals grind
  | pin t r g ht hc =>
    obtain ⟨hg, hf⟩ := hholds t r g ht
    refine ⟨fun g' hg' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlog⟩
    · by_cases e : g' = g
      · subst e; simp only [upd_apply, ↓reduceIte]; exact (hgen g' hg').enter hf hc (by simp [ht])
      · simp only [upd_apply, e, ↓reduceIte]; exact (hgen g' hg').other (by simp [ht]) (by simp; omega)
    all_goals simp only [Gen.enter]; grind
  | retry t r g ht hc =>
    refine ⟨fun g hg => (hgen g hg).other (by simp [ht]) (by simp), hact, hlast, hold, hfin, hfinc, ?_, ?_, hlog⟩ <;> grind
  | leave t r g ht =>
    have hg := hruns t r g ht
    have e1 : ((s.gens g).leave t).final = (s.gens g).final := by unfold Gen.leave; split <;> rfl
    have e2 : ((s.gens g).leave t).closing = (s.gens g).closing := by unfold Gen.leave; split <;> rfl
    have hm := (hgen g hg).made
    refine ⟨fun g' hg' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases e : g' = g
      · subst e; simp only [upd_apply, ↓reduceIte]; exact (hgen g' hg').leave ht
      · simp only [upd_apply, e, ↓reduceIte]; exact (hgen g' hg').other (by simp [ht]; omega) (by simp)
    all_goals grind
  | request full hs => constructor <;> grind
  | drop full hs => constructor <;> grind
  | fail full hs => constructor <;> grind
  | swap full final c hs hf hm =>
    have hnr : ∀ t r, s.who t ≠ .running r s.count := fun t r e => absurd (hruns t r _ e) (by omega)
    refine ⟨fun g' hg' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlog⟩
    · by_cases e : g' = s.count
      · subst e; simp only [upd_apply, ↓reduceIte]; exact .fresh hm hnr
      · simp only [upd_apply, e, ↓reduceIte]; exact hgen g' (by simp only at hg'; omega)
    · intro g e
      obtain rfl := Option.some.inj e
      exact ⟨by simp only; omega, by simp [Gen.fresh]⟩
    · intro g e hl
      obtain rfl := Option.some.inj e
      have : final = true := by simpa [Gen.fresh] using hl
      subst this
      exact .inr (.inr ⟨_, rfl⟩)
    · intro f o e
      obtain ⟨-, ho⟩ := Stage.swapped.inj e
      obtain ⟨o1, o2⟩ := hact o ho
      have o3 : (s.gens o).final = false := by
        cases hl : (s.gens o).final with
        | false => rfl
        | true => rcases hlast o ho hl with e | e | ⟨_, e⟩ <;> rw [hs] at e <;> cases e
      have ne : o ≠ s.count := by omega
      simp only [upd_apply, ne, ↓reduceIte]
      exact ⟨by omega, o3, o2, fun e => ne (Option.some.inj e).symm⟩
    · intro f o e g eg
      obtain rfl := Option.some.inj eg
      simpa [Gen.fresh] using (Stage.swapped.inj e).1
    · intro e; cases e
    · intro t r g e
      obtain ⟨h1, h2⟩ := hholds t r g e
      have ne : g ≠ s.count := by omega
      simp only [upd_apply, ne, ↓reduceIte]
      exact ⟨by omega, h2⟩
    · intro t r g e
      have := hruns t r g e
      simp only; omega
  | close final old hs =>
    obtain ⟨h1, h2, h3, h4⟩ := hold _ _ hs
    refine ⟨fun g' hg' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlog⟩
    · by_cases e : g' = old
      · subst e; simp only [upd_apply, ↓reduceIte]; exact (hgen g' hg').close h2 h3
      · simp only [upd_apply, e, ↓reduceIte]; exact hgen g' hg'
    all_goals simp only [Gen.close]; grind
  | first final hs => constructor <;> grind
  | settle hs => constructor <;> grind
  | finish final hs => constructor <;> grind
  | unmap g hg hd =>
    refine ⟨fun g' hg' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlog⟩
    · by_cases e : g' = g
      · subst e; simp only [upd_apply, ↓reduceIte]; exact (hgen g' hg').unmap hd
      · simp only [upd_apply, e, ↓reduceIte]; exact hgen g' hg'
    all_goals simp only [Gen.unmap]; grind

theorem Reach.inv {Made : C → Prop} {s : State C R} (h : Reach Made s) : Inv Made s := by
  induction h with
  | init h => exact .init h
  | step _ st ih => exact ih.step st

/-- **Code that is being executed is mapped**, nobody is about to unmap it, and the compiler made it for this handle. -/
theorem Reach.runs_mapped {Made : C → Prop} {s : State C R} (h : Reach Made s) {t g : Nat} {r : R} (ht : s.who t = .running r g) :
    (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧ Made (s.gens g).code := by
  have I := h.inv
  have G := I.gen g (I.runs t r g ht)
  have key : ¬ ((s.gens g).closing = true ∧ (s.gens g).pins = 0) := by
    rintro ⟨hc, hp⟩
    cases hf : (s.gens g).final with
    | true => rw [G.last hf] at hc; cases hc
    | false =>
      have := List.length_pos_of_mem ((G.mem t).mpr ⟨hf, r, ht⟩)
      have := G.pins
      omega
  have e := G.ends
  rw [ite_eq_right key] at e
  exact ⟨by omega, by cases hd : (s.gens g).due <;> simp [hd] at e ⊢, G.made⟩

/-- A version is unmapped at most once. -/
theorem Reach.unmaps_le_one {Made : C → Prop} {s : State C R} (h : Reach Made s) {g : Nat} (hg : g < s.count) : (s.gens g).unmaps ≤ 1 := by
  have e := (h.inv.gen g hg).ends
  split at e <;> omega

/-- A closed version without readers is unmapped, or somebody has it to unmap. -/
theorem Reach.handed_over {Made : C → Prop} {s : State C R} (h : Reach Made s) {g : Nat} (hg : g < s.count) (hc : (s.gens g).closing = true)
    (hp : (s.gens g).pins = 0) : (s.gens g).unmaps = 1 ∨ (s.gens g).due = true := by
  have e := (h.inv.gen g hg).ends
  rw [ite_eq_left ⟨hc, hp⟩] at e
  cases hd : (s.gens g).due
  · exact .inl (by simpa [hd] using e)
  · exact .inr rfl

/-- The current version is never unmapped, so a caller can always get one. -/
theorem Reach.active_mapped {Made : C → Prop} {s : State C R} (h : Reach Made s) {g : Nat} (hg : s.active = some g) :
    g < s.count ∧ (s.gens g).closing = false ∧ (s.gens g).unmaps = 0 ∧ (s.gens g).due = false := by
  obtain ⟨h1, h2⟩ := h.inv.active g hg
  have e := (h.inv.gen g h1).ends
  rw [ite_eq_right (by simp [h2])] at e
  exact ⟨h1, h2, by omega, by cases hd : (s.gens g).due <;> simp [hd] at e ⊢⟩

/-- `cabi_publish_gen` never replaces a last version, which its readers do not count themselves in. -/
theorem Reach.replaced_not_last {Made : C → Prop} {s : State C R} (h : Reach Made s) {full : Bool} (hs : s.stage = .busy full) {g : Nat}
    (hg : s.active = some g) : (s.gens g).final = false := by
  cases hf : (s.gens g).final with
  | false => rfl
  | true => rcases h.inv.last g hg hf with e | e | ⟨o, e⟩ <;> rw [hs] at e <;> cases e

/-- **Every call that came back ran code made for this handle**, or found none and was interpreted by its caller. -/
theorem Reach.served {Made : C → Prop} {s : State C R} (h : Reach Made s) {r : R} {c : C} (hl : (r, some c) ∈ s.log) : Made c :=
  h.inv.log _ hl c rfl

end

/-! ## A run in which a version is replaced under its reader -/

namespace Witness

/-- Version `false` is replaced by the last version `true`. -/
def s0 : State Bool Unit := ⟨1, fun _ => .fresh false false, some 0, .rest, fun _ => .idle, []⟩

/-- Thread 0 enters the first version; it is replaced and closed while thread 0 is inside, and unmapped after thread 0 has left. Thread 1
    holds a pointer to the old version from before, is turned away by the closing bit, and runs the new one. -/
theorem replaced : ∃ s : State Bool Unit, Reach (fun _ => True) s ∧ (s.gens 0).unmaps = 1 ∧ s.log = [((), some true), ((), some false)] ∧ s.stage = .done := by
  have h0 : Reach (fun _ => True) s0 := .init ⟨fun _ => rfl, rfl, .inr ⟨false, false, trivial, rfl, rfl, rfl, rfl⟩⟩
  have h1 := h0.step (.call 0 () rfl)
  have h2 := h1.step (.load 0 () 0 rfl (by decide))
  have h3 := h2.step (.pin 0 () 0 rfl rfl)
  have h4 := h3.step (.call 1 () rfl)
  have h5 := h4.step (.load 1 () 0 rfl (by decide))
  have h6 := h5.step (.request true rfl)
  have h7 := h6.step (.swap true true true rfl (fun _ => rfl) trivial)
  have h8 := h7.step (.close true 0 rfl)
  have h9 := h8.step (.finish true rfl)
  have h10 := h9.step (.retry 1 () 0 rfl rfl)
  have h11 := h10.step (.leave 0 () 0 rfl)
  have h12 := h11.step (.unmap 0 (by decide) rfl)
  have h13 := h12.step (.load 1 () 1 rfl (by decide))
  have h14 := h13.step (.leave 1 () 1 rfl)
  exact ⟨_, h14, rfl, rfl, rfl⟩

end Witness

#trjitt_verify_axioms Reach.runs_mapped
#trjitt_verify_axioms Reach.unmaps_le_one
#trjitt_verify_axioms Reach.handed_over
#trjitt_verify_axioms Reach.active_mapped
#trjitt_verify_axioms Reach.replaced_not_last
#trjitt_verify_axioms Reach.served
#trjitt_verify_axioms Witness.replaced

end Trjitt.Tiered
