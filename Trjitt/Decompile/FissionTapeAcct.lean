import Trjitt.Decompile.FissionTapeRun
import Trjitt.Decompile.FissionTapeInner

/-!
# The accounts' bytes, the System program, and accounts after a program

What the checker does to the accounts' cells is what the reference does to the accounts' memory.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- Two states that differ in the accounts' fixed cells at most. -/
def OnlyFixed (τ τ' : XSt) : Prop := τ' = { τ with fixed := τ'.fixed }

theorem OnlyFixed.rfl {τ : XSt} : OnlyFixed τ τ := by cases τ; exact Eq.refl _
theorem OnlyFixed.trans {a b c : XSt} (h : OnlyFixed a b) (g : OnlyFixed b c) : OnlyFixed a c := by
  unfold OnlyFixed at *; rw [g, h]

/-- The byte is in one of the pieces of the accounts `uses`. -/
def Seen (T : FissionCert.Shape) (lim : Nat → Nat) (uses : List Use) (a : Nat) : Prop :=
  ∃ u ∈ uses, ∃ p ∈ piecesOf T lim u.t, p.1 ≤ a ∧ a < p.1 + p.2

def Touches (P : Nat → Prop) (M M' : Mem) : Prop := ∀ a, M' a ≠ M a → P a

theorem Touches.refl {P : Nat → Prop} (M : Mem) : Touches P M M := fun _ h => absurd rfl h
theorem Touches.trans {P : Nat → Prop} {A B C : Mem} (h : Touches P A B) (g : Touches P B C) : Touches P A C := fun a hne => by
  by_cases e : C a = B a
  · exact h a (by rw [← e]; exact hne)
  · exact g a e

/-- `M` with `b` in place of the `n` bytes from `a` on. -/
def putM (M : Mem) (a n : Nat) (b : Nat → UInt8) : Mem := fun x => if a ≤ x ∧ x < a + n then b (x - a) else M x

theorem putM_touches {P : Nat → Prop} {M : Mem} {a n : Nat} {b : Nat → UInt8} (h : ∀ x, a ≤ x → x < a + n → P x) : Touches P M (putM M a n b) := fun x hne => by
  unfold putM at hne
  split at hne
  · rename_i g; exact h x g.1 g.2
  · exact absurd rfl hne

theorem writeM_putM (M : Mem) (a : Nat) (v : UInt64) : writeM M a .b8 v = putM M a 8 (byteOf v) := rfl

theorem all_range {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) : ∀ i, i < n → p i = true := fun i hi =>
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

section
variable {E : World} {X : XEnv} {δ : Nat → Int} {τ : XSt} {Mc : Mem}

theorem acctCells_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (a n : Nat) :
    Spec E (acctCells X τ a n) fun cs => cs.length = n ∧ ∀ i, (hi : i < cs.length) → cs[i].Good E X.wins (Mc (a + i)) := by
  unfold acctCells
  refine Spec.guard fun hc => Spec.pure ⟨by simp, fun i hi => ?_⟩
  simp only [List.getElem_map, List.getElem_range]
  exact h.read_fixed hX (all_range hc i (by simpa using hi))

theorem wordIs_eq {v : UInt64} {b : Nat → UInt8} (h : WordIs v b 8) {M : Mem} {a : Nat} (g : ∀ i, i < 8 → M (a + i) = b i) : v = readM M a .b8 :=
  WordIs.eq h fun i hi => by rw [readM_is M a .b8 i hi]; show (if i < 8 then _ else _) = _; rw [if_pos hi, if_pos hi]; exact g i hi

theorem word_of (hX : XOk E X δ) {cs : List Cell} {b : Nat → UInt8} (hn : cs.length ≤ 8) (h : ∀ i, (hi : i < cs.length) → cs[i].Good E X.wins (b i)) :
    Spec E (word (noFrame X) cs) fun r => WordIs (r.val E) b cs.length :=
  word_spec (F := noFrame X) hX.wins hn fun i hi => by rw [Nat.zero_add]; exact h i hi

theorem acctKnown_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (a : Nat) :
    Spec E (acctKnown X τ a 8) fun v => v = readM Mc a .b8 := by
  unfold acctKnown
  refine Spec.bind (acctCells_spec hX h a 8) fun cs hcs => Spec.bind (word_of hX (by rw [hcs.1]; exact Nat.le_refl _) hcs.2) fun x hx => Spec.bind Spec.table fun t ok => ?_
  split
  · rename_i v hv
    have hv' := Facts.value_sound hX.facts ok hv
    rw [hcs.1, hv'] at hx
    exact Spec.pure (wordIs_eq hx fun i _ => rfl)
  · exact Spec.fail

theorem knownLen_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (t : Nat) : Spec E (knownLen X τ t) fun n => n = lenOf Mc t := by
  unfold knownLen
  exact Spec.bind (acctKnown_spec hX h _) fun v hv => Spec.pure (by rw [hv]; rfl)

theorem putCells_ok (hX : XOk E X δ) {moved : Std.HashMap Nat (Nat × Cell)} {b : Nat → UInt8} : ∀ (cs : List Cell) (a : Nat) (m : Std.HashMap Nat Cell) (M : Mem),
    AcctRel E X m moved M → (∀ i, i < cs.length → clearOf X true (a + i) = true) → (∀ i, (hi : i < cs.length) → cs[i].Good E X.wins (b i)) →
    AcctRel E X (putCells a cs m) moved (putM M a cs.length b) := by
  intro cs
  induction cs generalizing b with
  | nil =>
    intro a m M h _ _
    have : putM M a 0 b = M := funext fun x => by unfold putM; rw [if_neg (by omega)]
    simpa [putCells, this] using h
  | cons c cs ih =>
    intro a m M h hc hg
    have h1 := h.write_fixed hX (c := c) (b := b 0) (hc 0 (by simp)) (hg 0 (by simp)).1 (hg 0 (by simp)).2
    have := ih (b := fun i => b (i + 1)) (a + 1) _ _ h1 (fun i hi => by have := hc (i + 1) (by simpa using hi); rwa [show a + 1 + i = a + (i + 1) by omega])
      (fun i hi => hg (i + 1) (by simpa using hi))
    have e : putM (upd M a (b 0)) (a + 1) cs.length (fun i => b (i + 1)) = putM M a (c :: cs).length b := funext fun x => by
      simp only [putM, upd, List.length_cons]
      by_cases h0 : x = a
      · subst h0; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), Nat.sub_self]
      · by_cases h1 : a + 1 ≤ x ∧ x < a + 1 + cs.length
        · rw [if_pos h1, if_pos (by omega)]; congr 1; omega
        · rw [if_neg h1, if_neg h0, if_neg (by omega)]
    rw [← e]
    exact this

theorem setAcct_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (a : Nat) (cs : List Cell) {b : Nat → UInt8}
    (hg : ∀ i, (hi : i < cs.length) → cs[i].Good E X.wins (b i)) :
    Spec E (setAcct X τ a cs) fun τ' => OnlyFixed τ τ' ∧ AcctRel E X τ'.fixed τ'.moved (putM Mc a cs.length b) := by
  unfold setAcct
  exact Spec.guard fun hc => Spec.pure ⟨rfl, putCells_ok hX _ _ _ _ h (all_range hc) hg⟩

theorem setWord_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (a : Nat) (x : Atom) :
    Spec E (setWord X τ a x) fun τ' => OnlyFixed τ τ' ∧ AcctRel E X τ'.fixed τ'.moved (writeM Mc a .b8 (x.val E)) := by
  unfold setWord
  refine Spec.bind Spec.table fun t ok => (setAcct_spec hX h a _ (b := byteOf (x.val E)) fun i hi => ?_).mono fun τ' h' => ⟨h'.1, by rw [writeM_putM]; simpa using h'.2⟩
  simp only [List.getElem_map, List.getElem_range]
  exact storeCell_spec (F := noFrame X) hX.wins ok x (by simpa using hi)

theorem zero_cells {M : Mem} {a : Nat} {cs : List Cell} (hz : cs = (List.range 32).map fun _ => .k 0)
    (hg : ∀ i, (hi : i < cs.length) → cs[i].Good E X.wins (M (a + i))) : (List.range 32).all (fun j => M (a + j) = 0) = true := by
  rw [List.all_eq_true]
  intro j hj
  have hj := List.mem_range.mp hj
  have := (hg j (by rw [hz]; simpa using hj)).1
  simp only [hz, List.getElem_map, Cell.Is] at this
  simpa using this

theorem isPlain_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (t : Nat) : Spec E (isPlain X τ t) fun _ => lenOf Mc t = 0 ∧ systemOwned Mc t = true := by
  unfold isPlain
  exact Spec.bind (knownLen_spec hX h t) fun l hl => Spec.bind (acctCells_spec hX h _ _) fun cs hcs => Spec.ensure fun hp =>
    ⟨by rw [← hl]; exact hp.1, zero_cells hp.2 hcs.2⟩

theorem sure_spec (hX : XOk E X δ) (x : Atom) (w : String) : Spec E (sure X x w) fun _ => x.val E ≠ 0 := by
  unfold sure
  exact Spec.bind Spec.table fun t ok => Spec.ensure fun hd => by simpa using Facts.decide_sound hX.facts ok hd

theorem leu_true {a b : UInt64} (h : BinOp.eval .leu a b ≠ 0) : a ≤ b := by
  simp only [BinOp.eval, bit] at h
  by_cases g : a ≤ b
  · exact g
  · simp [g] at h

theorem lamAtom_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (t : Nat) : Spec E (lamAtom X τ t) fun x => x.val E = lamOf Mc t := by
  unfold lamAtom
  refine Spec.bind (acctCells_spec hX h _ _) fun cs hcs => (word_of hX (by rw [hcs.1]; exact Nat.le_refl _) hcs.2).mono fun x hx => ?_
  rw [hcs.1] at hx
  exact wordIs_eq hx fun i _ => rfl

theorem moveLamports_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (a b : Nat) (n : Atom) :
    Spec E (moveLamports X τ a b n) fun τ' => OnlyFixed τ τ' ∧ ∃ M', transfer Mc a b (n.val E) = some M' ∧ AcctRel E X τ'.fixed τ'.moved M' ∧
      Touches (fun x => (a * 2 ^ 24 ≤ x ∧ x < a * 2 ^ 24 + 8) ∨ (b * 2 ^ 24 ≤ x ∧ x < b * 2 ^ 24 + 8)) Mc M' := by
  unfold moveLamports
  refine Spec.bind (isPlain_spec hX h a) fun _ hp => Spec.bind (lamAtom_spec hX h a) fun la hla => Spec.bind (lamAtom_spec hX h b) fun lb hlb =>
    Spec.bind (bin_spec _ _ _) fun c1 hc1 => Spec.bind (sure_spec hX _ _) fun _ h1 => Spec.bind (bin_spec _ _ _) fun s hs => Spec.bind (bin_spec _ _ _) fun c2 hc2 =>
    Spec.bind (sure_spec hX _ _) fun _ h2 => ?_
  rw [hc1] at h1
  rw [hc2] at h2
  have g1 := leu_true h1
  have g2 := leu_true h2
  rw [hla] at g1
  have hsv : s.val E = lamOf Mc b + n.val E := by rw [hs, hlb]; rfl
  rw [hlb, hsv] at g2
  have cond : lenOf Mc a = 0 ∧ systemOwned Mc a ∧ n.val E ≤ lamOf Mc a ∧ (lamOf Mc b).toNat + (n.val E).toNat < 2 ^ 64 := by
    refine ⟨hp.1, hp.2, g1, ?_⟩
    have g3 := UInt64.le_iff_toNat_le.mp g2
    rw [UInt64.toNat_add] at g3
    have := (lamOf Mc b).toNat_lt
    have := (n.val E).toNat_lt
    omega
  unfold transfer
  rw [if_pos cond]
  refine Spec.ite (fun e => Spec.pure ⟨.rfl, Mc, by rw [if_pos e], h, .refl _⟩) fun e => ?_
  rw [if_neg e]
  refine Spec.bind (bin_spec _ _ _) fun d hd => Spec.bind (setWord_spec hX h _ _) fun τ1 h1 => (setWord_spec hX h1.2 _ _).mono fun τ2 h2 => ⟨h1.1.trans h2.1, _, rfl, ?_, ?_⟩
  · have := h2.2
    rw [hsv, hd, hla] at this
    exact this
  · rw [writeM_putM, writeM_putM]
    exact (putM_touches fun x g1 g2 => .inl ⟨g1, g2⟩).trans (putM_touches fun x g1 g2 => .inr ⟨g1, g2⟩)

theorem newData_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (lim : Nat → Nat) (t : Nat) (n : UInt64) :
    Spec E (newData X lim τ t n) fun τ' => OnlyFixed τ τ' ∧ ∃ M', allocate Mc t n = some M' ∧ AcctRel E X τ'.fixed τ'.moved M' ∧
      Touches (fun x => (t * 2 ^ 24 + 8 ≤ x ∧ x < t * 2 ^ 24 + 8 + lim t) ∨ (metaAt t + 32 ≤ x ∧ x < metaAt t + 32 + 8)) Mc M' := by
  unfold newData
  refine Spec.bind (isPlain_spec hX h t) fun _ hp => Spec.guard fun hn => ?_
  have hn' := UInt64.le_iff_toNat_le.mp hn.1
  unfold allocate
  rw [if_pos ⟨hp.1, hp.2, by simp at hn'; omega⟩]
  refine Spec.bind (setAcct_spec hX h _ _ (b := fun _ => 0) fun i hi => ?_) fun τ1 h1 => (setAcct_spec hX h1.2 _ _ (b := byteOf n) fun i hi => ?_).mono fun τ2 h2 =>
    ⟨h1.1.trans h2.1, _, rfl, ?_, ?_⟩
  · simp only [List.getElem_replicate]; exact ⟨rfl, trivial⟩
  · simp only [List.getElem_map, List.getElem_range]; exact ⟨rfl, trivial⟩
  · have := h2.2
    simp only [List.length_replicate, List.length_map, List.length_range] at this
    exact this
  · rw [writeM_putM]
    exact Touches.trans (B := putM Mc (t * 2 ^ 24 + 8) n.toNat fun _ => 0) (putM_touches fun x g1 g2 => .inl ⟨g1, by have := hn.2; omega⟩) (putM_touches fun x g1 g2 => .inr ⟨g1, g2⟩)

/-- Cells that say the bytes `d`. -/
def DataIs (E : World) (X : XEnv) (ds : List Cell) (d : Nat → UInt8) : Prop := ∀ i, (hi : i < ds.length) → ds[i].Good E X.wins (d i)

theorem wordAt_spec (hX : XOk E X δ) {ds : List Cell} {d : Nat → UInt8} (hd : DataIs E X ds d) {o n : Nat} (hn : n ≤ 8) (hl : o + n ≤ ds.length) :
    Spec E (wordAt X ds o n) fun x => WordIs (x.val E) (fun i => d (o + i)) n := by
  unfold wordAt
  have hlen : ((ds.drop o).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
  refine (word_of hX (b := fun i => d (o + i)) (by omega) fun i hi => ?_).mono fun x hx => by rwa [hlen] at hx
  simp only [List.getElem_take, List.getElem_drop]
  exact hd _ _

theorem knownAt_spec (hX : XOk E X δ) {ds : List Cell} {d : Nat → UInt8} (hd : DataIs E X ds d) {o n : Nat} (hn : n ≤ 8) (hl : o + n ≤ ds.length) :
    Spec E (knownAt X ds o n) fun v => WordIs v (fun i => d (o + i)) n := by
  unfold knownAt
  refine Spec.bind (wordAt_spec hX hd hn hl) fun x hx => Spec.bind Spec.table fun t ok => ?_
  split
  · rename_i v hv
    rw [Facts.value_sound hX.facts ok hv] at hx
    exact Spec.pure hx
  · exact Spec.fail

theorem mem_pieces {T : FissionCert.Shape} {lim : Nat → Nat} {uses : List Use} {u : Use} (hu : u ∈ uses) {a : Nat} (p : Nat × Nat) (hp : p ∈ piecesOf T lim u.t)
    (h : p.1 ≤ a ∧ a < p.1 + p.2) : Seen T lim uses a := ⟨u, hu, p, hp, h⟩

theorem overdrawnX_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (uses : List Use) (ds : List Cell) {d : Nat → UInt8} (hd : DataIs E X ds d) :
    Spec E (overdrawnX X τ uses ds) fun b => b = true → overdrawn uses d ds.length Mc = true := by
  unfold overdrawnX overdrawn
  split
  · rename_i u v hu hv
    refine Spec.ite (fun hc => Spec.bind (knownAt_spec hX hd (by decide) (by omega)) fun op hop => Spec.ite (fun e2 => ?_) fun _ => Spec.pure fun h => by cases h)
      fun _ => Spec.pure fun h => by cases h
    refine Spec.bind (lamAtom_spec hX h _) fun la hla => Spec.bind (wordAt_spec hX hd (by decide) (by omega)) fun w hw => Spec.bind (bin_spec _ _ _) fun c hc1 =>
      Spec.bind Spec.table fun t ok => Spec.ite (fun hf => Spec.bind (isPlain_spec hX h _) fun _ hp => Spec.pure fun _ => ?_) fun _ => Spec.pure fun h => by cases h
    have hop' : op = readM d 0 .b4 := WordIs.eq hop (readM_is d 0 .b4)
    have ew : w.val E = readM d 4 .b8 := WordIs.eq hw (readM_is d 4 .b8)
    have hlt := Facts.decide_sound hX.facts ok hf
    rw [hc1, hla, ew] at hlt
    simp only [BinOp.eval, bit] at hlt
    replace hlt := show lamOf Mc _ < readM d 4 .b8 by simpa using hlt
    have hop2 : (readM d 0 .b4).toNat = 2 := by rw [← hop', e2]; rfl
    simp only [hu, hv, hop2, hc, hp, hlt, true_and, and_self, decide_true]
  · exact Spec.pure fun h => by cases h

theorem overdrawn_none {uses : List Use} {d : Nat → UInt8} {n : Nat} {M : Mem} (h : overdrawn uses d n M = true) : system uses d n M = none := by
  unfold overdrawn at h
  split at h
  · rename_i u v hu hv
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, -, -, -, -, -, h3⟩ := h
    have : transfer M u.t v.t (readM d 4 .b8) = none := by
      unfold transfer
      rw [if_neg fun g => absurd g.2.2.1 (UInt64.not_le.mpr h3)]
    unfold system
    simp only [hu, hv, Option.bind_eq_bind, Option.bind_some, guard, h2, this]
    repeat' split
    all_goals rfl
  · cases h

theorem systemX_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (lim : Nat → Nat) (uses : List Use) (ds : List Cell) {d : Nat → UInt8} (hd : DataIs E X ds d) :
    Spec E (systemX X lim τ uses ds) fun τ' => OnlyFixed τ τ' ∧ ∃ M', system uses d ds.length Mc = some M' ∧ AcctRel E X τ'.fixed τ'.moved M' ∧
      Touches (Seen X.T lim uses) Mc M' := by
  unfold systemX
  split
  · rename_i u hu
    have hum : u ∈ uses := List.mem_of_getElem? hu
    refine Spec.guard fun h4 => Spec.bind (knownAt_spec hX hd (by decide) (by omega)) fun op hop => ?_
    have hop' : op = readM d 0 .b4 := WordIs.eq hop (readM_is d 0 .b4)
    refine Spec.ite (fun e0 => ?_) fun _ => Spec.ite (fun e2 => ?_) fun _ => Spec.fail
    · split
      · rename_i v hv
        have hvm : v ∈ uses := List.mem_of_getElem? hv
        refine Spec.guard fun hc => Spec.bind (acctKnown_spec hX h _) fun z hz => Spec.guard fun hz0 => ?_
        refine Spec.bind (wordAt_spec hX hd (by decide) (by omega)) fun w hw => Spec.bind (moveLamports_spec hX h _ _ _) fun τ1 h1 => ?_
        obtain ⟨o1, M1, t1, r1, c1⟩ := h1
        refine Spec.bind (knownAt_spec hX hd (by decide) (by omega)) fun sp hsp => Spec.bind (newData_spec hX r1 lim _ _) fun τ2 h2 => ?_
        obtain ⟨o2, M2, t2, r2, c2⟩ := h2
        refine Spec.bind (acctCells_spec hX r2 _ _) fun cs hcs => Spec.guard fun hown => ?_
        have hsys := zero_cells hown hcs.2
        have hl : ((ds.drop 20).take 32).length = 32 := by simp only [List.length_take, List.length_drop]; omega
        refine (setAcct_spec hX r2 _ _ (b := fun j => d (20 + j)) fun i hi => ?_).mono fun τ3 h3 => ⟨(o1.trans o2).trans h3.1, _, ?_, h3.2, ?_⟩
        · simp only [List.getElem_take, List.getElem_drop]; exact hd _ _
        · have ew : w.val E = readM d 4 .b8 := WordIs.eq hw (readM_is d 4 .b8)
          have es : sp = readM d 12 .b8 := WordIs.eq hsp (readM_is d 12 .b8)
          have hz1 : lamOf Mc v.t = 0 := by rw [← hz0, hz]; rfl
          rw [ew] at t1
          rw [es] at t2
          have hop0 : (readM d 0 .b4).toNat = 0 := by rw [← hop', e0]; rfl
          unfold system
          simp only [hu, hv, Option.bind_eq_bind, Option.bind_some, guard, h4, if_true, hop0, hc, hz1, true_and, and_self, ne_eq, not_false_eq_true, pure, t1, t2]
          have ho : systemOwned M2 v.t = true := hsys
          rw [hl]
          show assign M2 v.t _ = _
          unfold assign
          rw [if_pos ho]
          rfl
        · refine Touches.trans (B := M2) (Touches.trans (B := M1) (fun a hne => ?_) (fun a hne => ?_)) (putM_touches fun x g1 g2 => ?_)
          · rcases c1 a hne with g | g
            · exact mem_pieces hum (u.t * 2 ^ 24, 8) (by simp [piecesOf]) g
            · exact mem_pieces hvm (v.t * 2 ^ 24, 8) (by simp [piecesOf]) g
          · rcases c2 a hne with g | g
            · exact mem_pieces hvm (v.t * 2 ^ 24 + 8, lim v.t) (by simp [piecesOf]) g
            · exact mem_pieces hvm (metaAt v.t + 32, 8) (by simp [piecesOf]) g
          · exact mem_pieces hvm (metaAt v.t, 32) (by simp [piecesOf]) ⟨g1, by rw [hl] at g2; exact g2⟩
      · exact Spec.fail
    · split
      · rename_i v hv
        have hvm : v ∈ uses := List.mem_of_getElem? hv
        refine Spec.guard fun hc => Spec.bind (wordAt_spec hX hd (by decide) (by omega)) fun w hw => (moveLamports_spec hX h _ _ _).mono fun τ1 h1 => ?_
        obtain ⟨o1, M1, t1, r1, c1⟩ := h1
        refine ⟨o1, M1, ?_, r1, fun a hne => ?_⟩
        · have ew : w.val E = readM d 4 .b8 := WordIs.eq hw (readM_is d 4 .b8)
          rw [ew] at t1
          have hop2 : (readM d 0 .b4).toNat = 2 := by rw [← hop', e2]; rfl
          unfold system
          simp only [hu, hv, Option.bind_eq_bind, Option.bind_some, guard, h4, if_true, hop2, hc, true_and, and_self, pure, t1]
        · rcases c1 a hne with g | g
          · exact mem_pieces hum (u.t * 2 ^ 24, 8) (by simp [piecesOf]) g
          · exact mem_pieces hvm (v.t * 2 ^ 24, 8) (by simp [piecesOf]) g
      · exact Spec.fail
  · exact Spec.fail

end

end Trjitt.Decompile.FissionCert
