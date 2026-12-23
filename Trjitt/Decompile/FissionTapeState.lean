import Trjitt.Decompile.FissionTapeAlu

/-!
# The checker's state and the machine's

`Sim F E c0 τ s`: in the world `E`, the machine state `s` is what the checker's state `τ` says.
Memory is related byte by byte (`MemRel`), the accounts' bytes by where they are among the
accounts (`AcctRel`): written at a fixed place, written through a window, or as they were.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## The layout of an input image -/

theorem find_span {l : List Span} (hp : l.Pairwise fun s r => s.off + s.len ≤ r.off ∧ (s.at' + s.len ≤ r.at' ∨ r.at' + r.len ≤ s.at'))
    {s : Span} (hs : s ∈ l) {j : Nat} (h : s.off ≤ j ∧ j < s.off + s.len) :
    l.find? (fun s => s.off ≤ j ∧ j < s.off + s.len) = some s := by
  induction l with
  | nil => cases hs
  | cons r l ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hs with rfl | hm
    · simp [h]
    · have := (hp.1 s hm).1
      rw [List.find?_cons_of_neg (by simp; omega)]
      exact ih hp.2 hm

theorem lay_of {f : Frame} (hf : f.Ok) {s : Span} (hs : s ∈ f.spans.toList) {j : Nat} (h : s.off ≤ j ∧ j < s.off + s.len) :
    f.lay j = some (s.at' + (j - s.off)) := by
  unfold Frame.lay
  rw [← Array.find?_toList, find_span hf.2.1 hs h]
  rfl

theorem lay_span {f : Frame} {j a : Nat} (h : f.lay j = some a) :
    ∃ s ∈ f.spans.toList, s.off ≤ j ∧ j < s.off + s.len ∧ a = s.at' + (j - s.off) := by
  unfold Frame.lay at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  rw [← Array.find?_toList] at hs
  have h1 := List.find?_some hs
  simp only [decide_eq_true_eq] at h1
  exact ⟨s, List.mem_of_find?_eq_some hs, h1.1, h1.2, rfl⟩

theorem lay_lt {f : Frame} (hf : f.Ok) {j a : Nat} (h : f.lay j = some a) : j < f.base.size := by
  obtain ⟨s, hs, h1, h2, -⟩ := lay_span h
  have := hf.1 s hs
  omega

theorem pairwise_cases {α : Type} {R : α → α → Prop} {l : List α} (hp : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    a = b ∨ R a b ∨ R b a := by
  induction l with
  | nil => cases ha
  | cons r l ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl rfl
    · exact .inr (.inl (hp.1 b hb))
    · exact .inr (.inr (hp.1 _ ‹_ ∈ l›))
    · exact ih hp.2 ‹a ∈ l› hb

theorem lay_inj {f : Frame} (hf : f.Ok) {i j a : Nat} (h : f.lay i = some a) (g : f.lay j = some a) : i = j := by
  obtain ⟨s, hs, h1, h2, h3⟩ := lay_span h
  obtain ⟨r, hr, g1, g2, g3⟩ := lay_span g
  rcases pairwise_cases hf.2.1 hs hr with rfl | e | e
  · omega
  · omega
  · omega

/-! ## What is known of memory -/

/-- The tape's derivations came to what its values say. -/
def DerivesOk (E : World) (X : XEnv) : Prop :=
  ∀ j, j < X.calls.size → ∀ f n, X.calls[j]!.spec.derive = some (f, n) →
    ∃ k b ws, deriveWords f n (X.calls[j]!.ins.map (Atom.val E)) = some (k, b, ws) ∧ E.T.getD X.calls[j]!.at' 0 = b ∧
      (∀ i, i < 4 → E.T.getD (X.calls[j]!.at' + 1 + i) 0 = ws.getD i 0) ∧ E.T.getD (X.calls[j]!.at' + 5) 0 = k.toUInt64

/-- What `X` and the world have to do with each other. -/
structure XOk (E : World) (X : XEnv) (δ : Nat → Int) : Prop where
  facts : FactsOk E X.facts
  wins : WinsOk E X.wins δ
  /-- The shape says nothing of bytes that a window can reach. -/
  org : ∀ w a, w < X.wins.size → X.wins[w]!.fixedAt = false → X.wins[w]!.zlo ≤ a → a < X.wins[w]!.zhi → X.T.known a = none
  derives : DerivesOk E X

/-- The accounts' bytes `Mc` are what the written cells say, and as they were elsewhere. -/
structure AcctRel (E : World) (X : XEnv) (fixed : Std.HashMap Nat Cell) (moved : Std.HashMap Nat (Nat × Cell)) (Mc : Mem) : Prop where
  fix : ∀ (a : Nat) (c : Cell), fixed[a]? = some c → c.Is E X.wins (Mc a) ∧ c.Ok X.wins ∧ clearOf X true a = true
  mov : ∀ (a v : Nat) (c : Cell), moved[a]? = some (v, c) →
    c.Is E X.wins (Mc (atx a (X.wins[v]!.d.val E))) ∧ c.Ok X.wins ∧
      ∃ w, InWin X.wins w a ∧ X.wins[w]!.rep = v ∧ X.wins[w]!.wrote = true ∧ X.wins[w]!.fixedAt = false
  rest : ∀ a : Nat, Mc a = X.T.start E.M a ∨ (∃ c, fixed[a]? = some c) ∨
    ∃ b v c, moved[b]? = some (v, c) ∧ a = atx b (X.wins[v]!.d.val E)

theorem clearOf_out {X : XEnv} {all : Bool} {a w : Nat} (h : clearOf X all a = true) (hw : w < X.wins.size)
    (hall : all = true ∨ X.wins[w]!.wrote = true) (hf : X.wins[w]!.fixedAt = false) :
    a < X.wins[w]!.zlo ∨ X.wins[w]!.zhi ≤ a := by
  unfold clearOf at h
  rw [Array.all_eq_true] at h
  have := h w hw
  rw [← getElem!_pos X.wins w hw] at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  rcases this with ((⟨h1, h2⟩ | h) | h) | h
  · rcases hall with e | e
    · rw [e] at h1; cases h1
    · rw [e] at h2; cases h2
  · exact .inl h
  · exact .inr h
  · rw [hf] at h; cases h

section
variable {E : World} {X : XEnv} {δ : Nat → Int}

/-- Where a window takes an address. -/
theorem InWin.at (hX : XOk E X δ) {w a : Nat} (h : InWin X.wins w a) :
    (atx a (X.wins[w]!.d.val E) : Int) = a + δ w ∧ (X.wins[w]!.zlo : Int) ≤ a + δ w ∧ (a : Int) + δ w < X.wins[w]!.zhi := by
  have hW := hX.wins.ok w h.1
  have := hW.low
  have := hW.high
  exact ⟨hW.at h.2.1 (Nat.le_of_lt h.2.2), by have := h.2.1; omega, by have := h.2.2; omega⟩

theorem InWin.rep_at (hX : XOk E X δ) {w a : Nat} (h : InWin X.wins w a) :
    atx a (X.wins[X.wins[w]!.rep]!.d.val E) = atx a (X.wins[w]!.d.val E) := by
  rw [(hX.wins.rep w h.1).2.2]

/-- Bytes of two windows, one of them written, are different bytes, or the windows move together. -/
theorem InWin.ne (hX : XOk E X δ) {w v a b : Nat} (h : InWin X.wins w a) (g : InWin X.wins v b)
    (hr : X.wins[w]!.rep ≠ X.wins[v]!.rep) (hw : X.wins[w]!.wrote = true ∨ X.wins[v]!.wrote = true) :
    atx a (X.wins[w]!.d.val E) ≠ atx b (X.wins[v]!.d.val E) := by
  have h1 := (h.at hX).1
  have g1 := (g.at hX).1
  have := hX.wins.apart w v h.1 g.1 hr hw
  have := h.2.1; have := h.2.2; have := g.2.1; have := g.2.2
  intro e
  rw [e] at h1
  omega

theorem InWin.inj (hX : XOk E X δ) {w v a b : Nat} (h : InWin X.wins w a) (g : InWin X.wins v b)
    (hr : X.wins[w]!.rep = X.wins[v]!.rep) (e : atx a (X.wins[w]!.d.val E) = atx b (X.wins[v]!.d.val E)) : a = b := by
  have h1 := (h.at hX).1
  have g1 := (g.at hX).1
  have h2 := (hX.wins.rep w h.1).2.1
  have g2 := (hX.wins.rep v g.1).2.1
  rw [hr] at h2
  rw [e] at h1
  omega

variable {fixed : Std.HashMap Nat Cell} {moved : Std.HashMap Nat (Nat × Cell)} {Mc : Mem}

/-- A byte at a fixed place that no written window reaches. -/
theorem AcctRel.read_fixed (hX : XOk E X δ) (h : AcctRel E X fixed moved Mc) {a : Nat} (hc : clearOf X false a = true) :
    ((fixed[a]?).getD (X.org a)).Is E X.wins (Mc a) ∧ ((fixed[a]?).getD (X.org a)).Ok X.wins := by
  cases hf : fixed[a]? with
  | some c => exact ⟨(h.fix a c hf).1, (h.fix a c hf).2.1⟩
  | none =>
    rcases h.rest a with e | ⟨c, e⟩ | ⟨b, v, c, e, he⟩
    · simp only [Option.getD_none, XEnv.org]
      unfold FissionCert.Shape.start at e
      cases hk : X.T.known a with
      | none => rw [hk] at e; exact ⟨e, trivial⟩
      | some b => rw [hk] at e; exact ⟨e, trivial⟩
    · rw [hf] at e; cases e
    · obtain ⟨-, -, w, hw, rfl, hwr, hfx⟩ := h.mov b v c e
      have hz := (hw.at hX)
      rw [hw.rep_at hX] at he
      rcases clearOf_out hc hw.1 (.inr hwr) hfx with g | g <;> omega

/-- A byte in a window. -/
theorem AcctRel.read_win (hX : XOk E X δ) (h : AcctRel E X fixed moved Mc) {w a : Nat} (hw : InWin X.wins w a)
    (hfx : X.wins[w]!.fixedAt = false) :
    (∀ c, moved[a]? = some (X.wins[w]!.rep, c) → c.Is E X.wins (Mc (atx a (X.wins[w]!.d.val E))) ∧ c.Ok X.wins) ∧
      (moved[a]? = none → Mc (atx a (X.wins[w]!.d.val E)) = E.M (atx a (X.wins[w]!.d.val E))) := by
  constructor
  · intro c hc
    have := h.mov a _ c hc
    rw [hw.rep_at hX] at this
    exact ⟨this.1, this.2.1⟩
  · intro hn
    rcases h.rest (atx a (X.wins[w]!.d.val E)) with e | ⟨c, e⟩ | ⟨b, v, c, e, he⟩
    · have hz := hw.at hX
      unfold FissionCert.Shape.start at e
      rw [hX.org w _ hw.1 hfx (by omega) (by omega)] at e
      exact e
    · have hz := hw.at hX
      rcases clearOf_out (h.fix _ c e).2.2 hw.1 (.inl rfl) hfx with g | g <;> omega
    · obtain ⟨-, -, u, hu, rfl, hwr, -⟩ := h.mov b v c e
      rw [hu.rep_at hX] at he
      by_cases hr : X.wins[w]!.rep = X.wins[u]!.rep
      · have := hw.inj hX hu hr he
        rw [this, e] at hn
        cases hn
      · exact absurd he (hw.ne hX hu hr (.inr hwr))

def upd (M : Mem) (a : Nat) (b : UInt8) : Mem := fun x => if x = a then b else M x

theorem AcctRel.write_fixed (hX : XOk E X δ) (h : AcctRel E X fixed moved Mc) {a : Nat} {c : Cell} {b : UInt8}
    (hc : clearOf X true a = true) (hb : c.Is E X.wins b) (ho : c.Ok X.wins) :
    AcctRel E X (fixed.insert a c) moved (upd Mc a b) where
  fix x d hx := by
    rw [Std.HashMap.getElem?_insert] at hx
    split at hx
    · rename_i e
      obtain rfl : a = x := by simpa using e
      cases hx
      exact ⟨by simpa [upd] using hb, ho, hc⟩
    · rename_i e
      have : x ≠ a := fun q => e (by simp [q])
      simpa [upd, this] using h.fix x d hx
  mov x v d hx := by
    obtain ⟨h1, h2, w, hw, rfl, hwr, hfx⟩ := h.mov x v d hx
    refine ⟨?_, h2, w, hw, rfl, hwr, hfx⟩
    have hz := hw.at hX
    have : atx x (X.wins[X.wins[w]!.rep]!.d.val E) ≠ a := fun q => by
      rw [hw.rep_at hX] at q
      rcases clearOf_out hc hw.1 (.inl rfl) hfx with g | g <;> omega
    simpa [upd, this] using h1
  rest x := by
    by_cases e : x = a
    · subst e
      exact .inr (.inl ⟨c, by simp⟩)
    · rcases h.rest x with g | ⟨d, g⟩ | g
      · exact .inl (by simpa [upd, e] using g)
      · refine .inr (.inl ⟨d, ?_⟩)
        rw [Std.HashMap.getElem?_insert]
        have : ¬ (a == x) = true := by simpa using fun q => e q.symm
        simpa [this] using g
      · exact .inr (.inr g)

theorem AcctRel.write_win (hX : XOk E X δ) (h : AcctRel E X fixed moved Mc) {w a : Nat} {c : Cell} {b : UInt8}
    (hw : InWin X.wins w a) (hwr : X.wins[w]!.wrote = true) (hfx : X.wins[w]!.fixedAt = false)
    (hs : ∀ v d, moved[a]? = some (v, d) → v = X.wins[w]!.rep)
    (hb : c.Is E X.wins b) (ho : c.Ok X.wins) :
    AcctRel E X fixed (moved.insert a (X.wins[w]!.rep, c)) (upd Mc (atx a (X.wins[w]!.d.val E)) b) where
  fix x d hx := by
    have := h.fix x d hx
    have hz := hw.at hX
    have ne : x ≠ atx a (X.wins[w]!.d.val E) := fun q => by
      rcases clearOf_out this.2.2 hw.1 (.inl rfl) hfx with g | g <;> omega
    simpa [upd, ne] using this
  mov x v d hx := by
    rw [Std.HashMap.getElem?_insert] at hx
    split at hx
    · rename_i e
      obtain rfl : a = x := by simpa using e
      cases hx
      refine ⟨?_, ho, w, hw, rfl, hwr, hfx⟩
      rw [hw.rep_at hX]
      simpa [upd] using hb
    · rename_i e
      obtain ⟨h1, h2, u, hu, rfl, h3⟩ := h.mov x v d hx
      refine ⟨?_, h2, u, hu, rfl, h3⟩
      rw [hu.rep_at hX] at h1 ⊢
      have ne : atx x (X.wins[u]!.d.val E) ≠ atx a (X.wins[w]!.d.val E) := by
        by_cases hr : X.wins[u]!.rep = X.wins[w]!.rep
        · exact fun q => e (by simp [hu.inj hX hw hr q])
        · exact hu.ne hX hw hr (.inr hwr)
      simpa [upd, ne] using h1
  rest x := by
    by_cases e : x = atx a (X.wins[w]!.d.val E)
    · exact .inr (.inr ⟨a, X.wins[w]!.rep, c, by simp, by rw [hw.rep_at hX]; exact e⟩)
    · rcases h.rest x with g | g | ⟨b', v, d, g, g'⟩
      · exact .inl (by simpa [upd, e] using g)
      · exact .inr (.inl g)
      · by_cases q : a = b'
        · subst q
          have := hs v d g
          subst this
          rw [hw.rep_at hX] at g'
          exact absurd g' e
        · refine .inr (.inr ⟨b', v, d, ?_, g'⟩)
          rw [Std.HashMap.getElem?_insert]
          have : ¬ (a == b') = true := by simpa using q
          simpa [this] using g

end

def stackCell (τ : XSt) (j : Nat) : Cell :=
  match τ.stack[j]? with
  | some c => c
  | none => if j < τ.stk0 then .k 0 else .unk

/-- `c` says `b`, and names only windows it may. -/
def Cell.Good (E : World) (ws : Array Win) (b : UInt8) (c : Cell) : Prop := c.Is E ws b ∧ c.Ok ws

/-- The bytes `B` of the regions are what `τ` says. -/
structure MemRel (F : FEnv) (E : World) (τ : XSt) (B : Rgn → Nat → UInt8) (Mc : Mem) : Prop where
  stack : ∀ j, j < F.f.stack → (stackCell τ j).Good E F.X.wins (B .stack j)
  heap : ∀ j, j < F.f.heap → ((τ.heap[j]?).getD (.k 0)).Good E F.X.wins (B .heap j)
  pad : ∀ j, j < F.f.base.size → F.f.lay j = none →
    ((τ.pad[j]?).getD (.k (F.f.base.get! j))).Good E F.X.wins (B .input j)
  input : ∀ j a, F.f.lay j = some a → B .input j = Mc a
  acct : AcctRel E F.X τ.fixed τ.moved Mc
  out : ∀ a, (∀ j, F.f.lay j ≠ some a) → Mc a = E.M1 a

/-- Everything of a state but memory. -/
structure SameRest (τ τ' : XSt) : Prop where
  pc : τ'.pc = τ.pc
  regs : τ'.regs = τ.regs
  frames : τ'.frames = τ.frames
  stk0 : τ'.stk0 = τ.stk0
  used : τ'.used = τ.used
  hops : τ'.hops = τ.hops
  calls : τ'.calls = τ.calls
  ret : τ'.ret = τ.ret ∧ τ'.retPid = τ.retPid

/-- Offset `o` of region `r` is where `p` is, for an access of `len` bytes. -/
def PlaceAt (F : FEnv) (E : World) (len : Nat) (wr : Bool) (r : Rgn) (o : Nat) : Place → Prop
  | .flat r' o' => r = r' ∧ o = o'
  | .win w a => r = .input ∧ F.X.wins[w]!.fixedAt = false ∧ (wr = true → F.X.wins[w]!.wrote = true) ∧
      ∀ i, i < len → InWin F.X.wins w (a + i) ∧ F.f.lay (o + i) = some (atx (a + i) (F.X.wins[w]!.d.val E))

def Rgn.size (F : FEnv) : Rgn → Nat
  | .stack => F.f.stack
  | .heap => F.f.heap
  | .input => F.f.base.size
  | .rodata => F.P.ro.size
  | .ext _ => 0

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {τ τ' : XSt} {B : Rgn → Nat → UInt8} {Mc : Mem}

theorem readCell_sound (hX : XOk E F.X δ) (h : MemRel F E τ B Mc)
    (hro : ∀ j, B .rodata j = F.P.ro.get! j) {len : Nat} {wr : Bool} {r : Rgn} {o i : Nat} {p : Place} {c : Cell}
    (hp : PlaceAt F E len wr r o p) (hi : i < len) (hfit : o + len ≤ Rgn.size F r)
    (hc : readCell F τ p i = .ok c) : c.Good E F.X.wins (B r (o + i)) := by
  cases p with
  | flat r' o' =>
    obtain ⟨rfl, rfl⟩ := hp
    cases r with
    | stack =>
      simp only [readCell, Except.ok.injEq] at hc
      have := h.stack (o + i) (by simp only [Rgn.size] at hfit; omega)
      rw [← hc]
      exact this
    | heap =>
      simp only [readCell, Except.ok.injEq] at hc
      have := h.heap (o + i) (by simp only [Rgn.size] at hfit; omega)
      rwa [hc] at this
    | rodata =>
      simp only [readCell, Except.ok.injEq] at hc
      subst hc
      exact ⟨hro _, trivial⟩
    | ext _ => simp [readCell] at hc
    | input =>
      simp only [readCell] at hc
      split at hc
      · rename_i hl
        cases hc
        exact h.pad (o + i) (by simp only [Rgn.size] at hfit; omega) hl
      · rename_i a hl
        split at hc
        · rename_i hcl
          cases hc
          rw [h.input _ _ hl]
          exact h.acct.read_fixed hX hcl
        · cases hc
  | win w a =>
    obtain ⟨rfl, hfx, -, hw⟩ := hp
    obtain ⟨hin, hl⟩ := hw i hi
    obtain ⟨h1, h2⟩ := h.acct.read_win hX hin hfx
    rw [h.input _ _ hl]
    simp only [readCell] at hc
    split at hc
    · rename_i v d hm
      split at hc
      · rename_i e
        cases hc
        subst e
        exact h1 _ hm
      · cases hc
    · rename_i hm
      cases hc
      refine ⟨?_, w, hin, rfl⟩
      simp only [Cell.Is]
      rw [hin.rep_at hX]
      exact h2 hm

def updB (B : Rgn → Nat → UInt8) (r : Rgn) (o : Nat) (b : UInt8) : Rgn → Nat → UInt8 :=
  fun r' j => if r' = r ∧ j = o then b else B r' j

theorem writeCell_sound (hX : XOk E F.X δ) (hf : F.f.Ok) (h : MemRel F E τ B Mc) {len : Nat} {r : Rgn} {o i : Nat} {p : Place}
    {c : Cell} {b : UInt8} (hp : PlaceAt F E len true r o p) (hi : i < len) (hg : c.Good E F.X.wins b)
    (hc : writeCell F τ p i c = .ok τ') :
    (∃ Mc', MemRel F E τ' (updB B r (o + i) b) Mc') ∧ SameRest τ τ' := by
  have ins : ∀ (m : Std.HashMap Nat Cell) (d : Cell) (j k : Nat), ((m.insert k c)[j]?).getD d = if j = k then c else (m[j]?).getD d := by
    intro m d j k
    rw [Std.HashMap.getElem?_insert]
    by_cases e : j = k
    · subst e; simp
    · have : ¬ (k == j) = true := by simpa using fun q => e q.symm
      simp [this, e]
  cases p with
  | flat r' o' =>
    obtain ⟨rfl, rfl⟩ := hp
    cases r with
    | stack =>
      simp only [writeCell, Except.ok.injEq] at hc
      subst hc
      refine ⟨⟨Mc, ⟨fun j hj => ?_, fun j hj => by simpa [updB] using h.heap j hj,
        fun j hj hl => by simpa [updB] using h.pad j hj hl, fun j a hl => by simpa [updB] using h.input j a hl, h.acct, h.out⟩⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      have := h.stack j hj
      unfold stackCell at this ⊢
      simp only [Std.HashMap.getElem?_insert, updB, true_and]
      by_cases e : j = o + i
      · subst e; simpa using hg
      · have ne : ¬ (o + i == j) = true := by simpa using fun q => e q.symm
        simpa [ne, e] using this
    | heap =>
      simp only [writeCell, Except.ok.injEq] at hc
      subst hc
      refine ⟨⟨Mc, ⟨fun j hj => by simpa [updB, stackCell] using h.stack j hj, fun j hj => ?_,
        fun j hj hl => by simpa [updB] using h.pad j hj hl, fun j a hl => by simpa [updB] using h.input j a hl, h.acct, h.out⟩⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      have := h.heap j hj
      simp only [ins, updB, true_and]
      split
      · exact hg
      · exact this
    | rodata => simp [writeCell] at hc
    | ext _ => simp [writeCell] at hc
    | input =>
      simp only [writeCell] at hc
      split at hc
      · rename_i hl
        cases hc
        refine ⟨⟨Mc, ⟨fun j hj => by simpa [updB, stackCell] using h.stack j hj, fun j hj => by simpa [updB] using h.heap j hj,
          fun j hj hl => ?_, fun j a hl' => ?_, h.acct, h.out⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · have := h.pad j hj hl
          simp only [ins, updB, true_and]
          split
          · exact hg
          · exact this
        · have ne : j ≠ o + i := fun e => by rw [e, hl] at hl'; cases hl'
          simpa [updB, ne] using h.input j a hl'
      · rename_i a hl
        split at hc
        · rename_i hcl
          cases hc
          refine ⟨⟨upd Mc a b, ⟨fun j hj => by simpa [updB, stackCell] using h.stack j hj, fun j hj => by simpa [updB] using h.heap j hj,
            fun j hj hl' => ?_, fun j a' hl' => ?_, h.acct.write_fixed hX hcl hg.1 hg.2,
            fun x hx => by
              have ne : x ≠ a := fun e => hx _ (e ▸ hl)
              simpa [upd, ne] using h.out x hx⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
          · have ne : j ≠ o + i := fun e => by rw [e, hl] at hl'; cases hl'
            simpa [updB, ne] using h.pad j hj hl'
          · by_cases e : j = o + i
            · subst e
              rw [hl] at hl'
              cases hl'
              simp [updB, upd]
            · have ne : a' ≠ a := fun q => e (by subst q; exact lay_inj hf hl' hl)
              simpa [updB, upd, e, ne] using h.input j a' hl'
        · cases hc
  | win w a =>
    obtain ⟨rfl, hfx, hwr, hw⟩ := hp
    obtain ⟨hin, hl⟩ := hw i hi
    have main : (∀ v d, τ.moved[a + i]? = some (v, d) → v = F.X.wins[w]!.rep) →
        (∃ Mc', MemRel F E { τ with moved := τ.moved.insert (a + i) (F.X.wins[w]!.rep, c) } (updB B .input (o + i) b) Mc') ∧
        SameRest τ { τ with moved := τ.moved.insert (a + i) (F.X.wins[w]!.rep, c) } := fun hs => by
      refine ⟨⟨upd Mc (atx (a + i) (F.X.wins[w]!.d.val E)) b, ⟨fun j hj => by simpa [updB, stackCell] using h.stack j hj,
        fun j hj => by simpa [updB] using h.heap j hj,
        fun j hj hl' => ?_, fun j a' hl' => ?_, h.acct.write_win hX hin (hwr rfl) hfx hs hg.1 hg.2,
        fun x hx => by
          have ne : x ≠ atx (a + i) (F.X.wins[w]!.d.val E) := fun e => hx _ (e ▸ hl)
          simpa [upd, ne] using h.out x hx⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · have ne : j ≠ o + i := fun e => by rw [e, hl] at hl'; cases hl'
        simpa [updB, ne] using h.pad j hj hl'
      · by_cases e : j = o + i
        · subst e
          rw [hl] at hl'
          cases hl'
          simp [updB, upd]
        · have ne : a' ≠ atx (a + i) (F.X.wins[w]!.d.val E) := fun q => e (by subst q; exact lay_inj hf hl' hl)
          simpa [updB, upd, e, ne] using h.input j a' hl'
    simp only [writeCell] at hc
    split at hc
    · rename_i v d hm
      split at hc
      · rename_i e
        cases hc
        subst e
        exact main fun v' d' h' => by rw [hm] at h'; cases h'; rfl
      · cases hc
    · rename_i hm
      cases hc
      exact main fun v' d' h' => by rw [hm] at h'; cases h'

theorem readCells_sound (hX : XOk E F.X δ) (h : MemRel F E τ B Mc)
    (hro : ∀ j, B .rodata j = F.P.ro.get! j) {len : Nat} {wr : Bool} {r : Rgn} {o : Nat} {p : Place}
    (hp : PlaceAt F E len wr r o p) (hfit : o + len ≤ Rgn.size F r) : ∀ (n k : Nat) (cs : List Cell), k + n ≤ len →
    readCells F τ p k n = .ok cs → cs.length = n ∧ ∀ i, (hi : i < cs.length) → cs[i].Good E F.X.wins (B r (o + (k + i))) := by
  intro n
  induction n with
  | zero => intro k cs _ hc; cases hc; exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | succ n ih =>
    intro k cs hk hc
    simp only [readCells, bind, Except.bind] at hc
    cases h1 : readCell F τ p k with
    | error e => rw [h1] at hc; cases hc
    | ok c =>
      rw [h1] at hc
      cases h2 : readCells F τ p (k + 1) n with
      | error e => rw [h2] at hc; cases hc
      | ok l =>
        rw [h2] at hc
        cases hc
        obtain ⟨g1, g2⟩ := ih (k + 1) l (by omega) h2
        refine ⟨by simp [g1], fun i hi => ?_⟩
        cases i with
        | zero => exact readCell_sound hX h hro hp (by omega) hfit h1
        | succ i =>
          have := g2 i (by simpa using hi)
          simpa [show k + 1 + i = k + (i + 1) by omega] using this

theorem writeCells_sound (hX : XOk E F.X δ) (hf : F.f.Ok) {len : Nat} {r : Rgn} {o : Nat} {p : Place} {b : Nat → UInt8}
    (hp : PlaceAt F E len true r o p) : ∀ (cs : List Cell) (k : Nat) (τ : XSt) (B : Rgn → Nat → UInt8) (Mc : Mem),
    MemRel F E τ B Mc → k + cs.length ≤ len → (∀ i, (hi : i < cs.length) → cs[i].Good E F.X.wins (b (k + i))) →
    writeCells F p k cs τ = .ok τ' →
    ∃ B' Mc', MemRel F E τ' B' Mc' ∧ SameRest τ τ' ∧
      ∀ r' j, B' r' j = if r' = r ∧ o + k ≤ j ∧ j < o + k + cs.length then b (j - o) else B r' j := by
  intro cs
  induction cs with
  | nil =>
    intro k τ B Mc h _ _ hc
    cases hc
    refine ⟨B, Mc, h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r' j => ?_⟩
    rw [if_neg]
    simp only [List.length_nil]
    omega
  | cons c cs ih =>
    intro k τ B Mc h hk hg hc
    simp only [List.length_cons] at hk
    simp only [writeCells, bind, Except.bind] at hc
    cases h1 : writeCell F τ p k c with
    | error e => rw [h1] at hc; cases hc
    | ok τ1 =>
      rw [h1] at hc
      obtain ⟨⟨Mc1, m1⟩, s1⟩ := writeCell_sound hX hf h hp (by omega) (hg 0 (by simp)) h1
      obtain ⟨B', Mc', m2, s2, e2⟩ := ih (k + 1) τ1 _ Mc1 m1 (by omega) (fun i hi => by
        have := hg (i + 1) (by simpa using hi)
        simpa [show k + 1 + i = k + (i + 1) by omega] using this) hc
      refine ⟨B', Mc', m2, ⟨s2.pc.trans s1.pc, s2.regs.trans s1.regs, s2.frames.trans s1.frames, s2.stk0.trans s1.stk0,
        s2.used.trans s1.used, s2.hops.trans s1.hops, s2.calls.trans s1.calls, s2.ret.1.trans s1.ret.1, s2.ret.2.trans s1.ret.2⟩, fun r' j => ?_⟩
      rw [e2]
      simp only [List.length_cons, updB]
      by_cases hr : r' = r
      · subst hr
        simp only [true_and]
        by_cases h0 : j = o + k
        · subst h0
          rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
          congr 1
          omega
        · by_cases h3 : o + (k + 1) ≤ j ∧ j < o + (k + 1) + cs.length
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg h0, if_neg (by omega)]
      · simp [hr]

end

/-! ## The machine -/

structure Shaped (F : FEnv) (m : GuestMem) : Prop where
  stackV : m.stack.vaddr = 0x200000000
  stackN : m.stack.data.size = F.f.stack
  stackW : m.stack.writable = true
  heapV : m.heap.vaddr = 0x300000000
  heapN : m.heap.data.size = F.f.heap
  heapW : m.heap.writable = true
  inputV : m.input.vaddr = 0x400000000
  inputN : m.input.data.size = F.f.base.size
  inputW : m.input.writable = true
  roV : m.rodata.vaddr = roBase F.P
  ro : m.rodata.data = F.P.ro
  ext : m.extRegions = #[]

def bytesOf (m : GuestMem) (r : Rgn) (j : Nat) : UInt8 := (rgnData m r).get! j

/-- Units charged. -/
def charge (E : World) (τ : XSt) : Nat :=
  τ.used + (τ.hops.map fun h => if h.1.val E = 0 then h.2 else 0).sum + (τ.calls.map fun c => (c.val E).toNat).sum

def RegIs (E : World) (x : Option Atom) (v : UInt64) : Prop := ∀ a, x = some a → v = a.val E

structure FrameIs (E : World) (f : FrameA) (g : CallFrame) : Prop where
  r6 : RegIs E f.r6 g.savedR6
  r7 : RegIs E f.r7 g.savedR7
  r8 : RegIs E f.r8 g.savedR8
  r9 : RegIs E f.r9 g.savedR9
  r10 : RegIs E f.r10 g.savedR10
  ret : g.returnPc = f.ret

/-- The return data is what `τ` says, if it says anything. -/
def RetIs (E : World) (ws : Array Win) (τ : XSt) (s : VmState) : Prop :=
  ∀ cs, τ.ret = some cs → s.returnData.size = cs.length ∧ (∀ i, (h : i < cs.length) → cs[i].Good E ws (s.returnData.get! i)) ∧ s.returnProgramId = τ.retPid

theorem RetIs.same {E : World} {ws : Array Win} {τ τ' : XSt} {s : VmState} (h : RetIs E ws τ s) (r : SameRest τ τ') : RetIs E ws τ' s := by
  intro cs hc
  rw [r.ret.1] at hc
  rw [r.ret.2]
  exact h cs hc

structure Sim (F : FEnv) (E : World) (c0 : Int) (τ : XSt) (s : VmState) : Prop where
  pc : s.pc = τ.pc
  nregs : s.regs.size = 11
  nsym : τ.regs.size = 11
  regs : ∀ i, i < 11 → RegIs E (τ.regs.getD i none) s.regs[i]!
  nframes : s.frames.size = τ.frames.size
  frames : ∀ i, i < τ.frames.size → FrameIs E τ.frames[i]! s.frames[i]!
  cu : s.cu.toInt = c0 - charge E τ
  shape : Shaped F s.mem
  mem : ∃ Mc, MemRel F E τ (bytesOf s.mem) Mc
  ret : RetIs E F.X.wins τ s

/-- What the checker's context is, and what holds of the instruction it is in. -/
structure FOk (F : FEnv) : Prop where
  cx : F.cx = ctxOf F.P F.f
  frame : F.f.Ok
  wins : ∀ W ∈ F.X.wins.toList, F.f.WinOk W

/-- The bytes of `d`, as a log of one-byte writes. -/
def logOf (d : ByteArray) : Nat → Sym.Log
  | 0 => []
  | n + 1 => (n, .b1, .k (d.get! n).toUInt64) :: logOf d n

theorem logOf_at (d : ByteArray) : ∀ (n j : Nat), j < n →
    ∃ e, Sym.Log.byteAt (logOf d n) j = some e ∧ ∀ ρ, (e.eval ρ).toUInt8 = d.get! j := by
  intro n
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    intro j h
    simp only [logOf, Sym.Log.byteAt]
    by_cases e : j = n
    · subst e
      refine ⟨_, by rw [if_pos ⟨Nat.le_refl _, by change j < j + 1; omega⟩], fun ρ => ?_⟩
      rw [Sym.mkBsel_eval]
      show ((((d.get! j).toUInt64) >>> (8 * (j - j)).toUInt64) &&& 255).toUInt8 = _
      rw [Nat.sub_self]
      have := Sym.bsel_byte (d.get! j)
      rw [this]
      simp
    · rw [if_neg (by change ¬(n ≤ j ∧ j < n + 1); omega)]
      exact ih j (by omega)

/-- The library's relation holds of every machine state of the right shape, with its contents as
constants: what the library proves of addresses holds of it. -/
theorem Shaped.rel {F : FEnv} (hF : FOk F) {s : VmState} (h : Shaped F s.mem) (hn : s.regs.size = 11) :
    ∃ (ρ : Sym.Env) (σ : Sym.St), Sym.Rel F.cx ρ s.cu.toInt σ s := by
  rw [hF.cx]
  have cellS : ∀ (d : ByteArray) (n : Nat), d.size = n → ∀ j, j < n → ∀ ρ,
      d.get! j = (((Sym.Log.byteAt (logOf d n) j).getD (.k 0)).eval ρ).toUInt8 := fun d n _ j hj ρ => by
    obtain ⟨e, he, hv⟩ := logOf_at d n j hj
    rw [he]
    exact (hv ρ).symm
  refine ⟨{ ver := F.P.p.version, input := s.mem.input.data },
    { pc := s.pc, regs := s.regs.map Sym.E.k
      frames := s.frames.map fun f => ⟨.k f.savedR6, .k f.savedR7, .k f.savedR8, .k f.savedR9, .k f.savedR10, f.returnPc⟩
      stack := logOf s.mem.stack.data F.f.stack, heap := logOf s.mem.heap.data F.f.heap, input := [], used := 0, steps := 0 }, ?_⟩
  refine {
    pc := rfl
    nregs := hn
    nsym := by simp [hn]
    regs := fun i hi => by
      rw [getElem!_pos (s.regs.map Sym.E.k) i (by simp [hn]; exact hi), getElem!_pos s.regs i (by rw [hn]; exact hi)]
      simp [Sym.E.eval]
    nframes := by simp
    frames := fun i hi => by
      have hi' : i < s.frames.size := by simpa using hi
      rw [getElem!_pos _ i hi, getElem!_pos s.frames i hi']
      simp only [Array.getElem_map]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    cu := by simp
    stack := ⟨h.stackV, h.stackN, h.stackW, fun j hj => cellS _ _ h.stackN j hj _⟩
    heap := ⟨h.heapV, h.heapN, h.heapW, fun j hj => cellS _ _ h.heapN j hj _⟩
    input := ⟨h.inputV, h.inputN, h.inputW, fun j _ => by simp [Sym.St.cell, Sym.Log.byteAt, ctxOf, Sym.lookup, Sym.E.eval]⟩
    rodata := ⟨h.roV, by rw [h.ro]; rfl, fun j v hv => by simp [ctxOf, Sym.lookup] at hv⟩
    next := by simp [h.ext, ctxOf]
    ext := fun i hi => by simp [ctxOf] at hi }

theorem shape_size {F : FEnv} (hF : FOk F) (r : Rgn) : (F.cx.shape r).size = Rgn.size F r := by
  rw [hF.cx]
  cases r <;> simp [Sym.Ctx.shape, ctxOf, Rgn.size]

end Trjitt.Decompile.FissionCert
