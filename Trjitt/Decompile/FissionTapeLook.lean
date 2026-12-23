import Trjitt.Decompile.FissionTapeAcct

/-!
# Settling the accounts, and reading what a call asks for

The checker reads a caller's memory where the machine reads it, and gets the same bytes; so the call
they parse is the same.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The addresses of a transaction's accounts differ. -/
def Distinct (T : FissionCert.Shape) (K : Mem) : Prop :=
  ∀ t u, t < T.accts.size → u < T.accts.size → (∀ j, j < 32 → keyOf T K t j = keyOf T K u j) → t = u

section
variable {E : World} {X : XEnv} {δ : Nat → Int} {τ : XSt} {Mc : Mem}

theorem lensOf_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) : ∀ (ts : List Nat) (l : List (Nat × Nat)), (∀ t n, l.lookup t = some n → n = lenOf Mc t) →
    Spec E (lensOf X τ ts l) fun r => (∀ t n, r.lookup t = some n → n = lenOf Mc t) ∧ (∀ t, (l.lookup t).isSome = true → (r.lookup t).isSome = true) ∧
      ∀ t ∈ ts, (r.lookup t).isSome = true := by
  intro ts
  induction ts with
  | nil => intro l hl; exact Spec.pure ⟨hl, fun _ h => h, fun _ h => by cases h⟩
  | cons t ts ih =>
    intro l hl
    unfold lensOf
    refine Spec.ite (fun h1 => (ih l hl).mono fun r hr => ⟨hr.1, hr.2.1, fun u hu => ?_⟩) fun h1 => Spec.bind (knownLen_spec hX h t) fun n hn => ?_
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact hr.2.1 _ h1
      · exact hr.2.2 u hu
    · refine (ih _ fun u m hm => ?_).mono fun r hr => ⟨hr.1, fun u hu => hr.2.1 u ?_, fun u hu => ?_⟩
      · rw [List.lookup_cons] at hm
        split at hm
        · rename_i e; cases hm; rw [hn, beq_iff_eq.mp e]
        · exact hl u m hm
      · rw [List.lookup_cons]; split; rfl; exact hu
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact hr.2.1 _ (by rw [List.lookup_cons]; simp)
        · exact hr.2.2 u hu

theorem lenIn_of {r : List (Nat × Nat)} (h : ∀ t n, r.lookup t = some n → n = lenOf Mc t) {t : Nat} (g : (r.lookup t).isSome = true) : lenIn r t = lenOf Mc t := by
  unfold lenIn
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp g
  rw [hn]; exact h t n hn

theorem mem_ownSlots {L : Lay} {t : Nat} : t ∈ ownSlots L ↔ ∃ s ∈ L.slots.toList, s.dup = none ∧ s.use.t = t := by
  unfold ownSlots
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    split at h
    · cases h
    · rename_i hd; exact ⟨s, hs, by simpa using hd, by simpa using h⟩
  · rintro ⟨s, hs, hd, rfl⟩
    exact ⟨s, hs, by simp [hd]⟩

theorem fold_insert {past : Nat → Bool} : ∀ (cut : List Nat) (m : Std.HashMap Nat Cell) (a : Nat),
    (cut.foldl (fun m a => bif past a then m.insert a (.k 0) else m) m)[a]? = if a ∈ cut ∧ past a = true then some (.k 0) else m[a]? := by
  intro cut
  induction cut with
  | nil => intro m a; simp
  | cons c cut ih =>
    intro m a
    rw [List.foldl_cons, ih]
    by_cases hp : past a = true
    · by_cases hc : a ∈ cut
      · simp [hp, hc]
      · by_cases e : c = a
        · subst e; simp [hp, hc]
        · have : a ≠ c := fun q => e q.symm
          simp only [hc, hp, and_true, if_false, List.mem_cons, this, or_false]
          cases past c with
          | true => rw [cond_true, Std.HashMap.getElem?_insert]; simp [e]
          | false => rfl
    · simp only [hp, and_false, if_false, Bool.false_eq_true]
      cases hcp : past c with
      | true =>
        rw [cond_true, Std.HashMap.getElem?_insert]
        have : c ≠ a := fun q => by subst q; exact hp hcp
        simp [this]
      | false => rfl

theorem settleX_spec (hX : XOk E X δ) (h : AcctRel E X τ.fixed τ.moved Mc) (lim : Nat → Nat) (uses : List Use) (L : Lay) :
    Spec E (settleX X lim uses L τ) fun τ' => OnlyFixed τ τ' ∧ ∃ M', settle L Mc = some M' ∧ AcctRel E X τ'.fixed τ'.moved M' ∧ Touches (Seen X.T lim uses) Mc M' := by
  unfold settleX
  refine Spec.bind (lensOf_spec hX h _ [] fun t n h => by simp at h) fun ls hls => Spec.guard fun hroom => ?_
  have hlen : ∀ t ∈ ownSlots L, lenIn ls t = lenOf Mc t := fun t ht => lenIn_of hls.1 (hls.2.2 t ht)
  have hr : ∀ t ∈ ownSlots L, lenIn ls t ≤ L.roomOf t ∧ L.roomOf t ≤ lim t ∧ L.roomOf t + 8 ≤ 2 ^ 24 ∧ t < X.T.accts.size ∧ t < 126 ∧ ∃ u ∈ uses, u.t = t := fun t ht => by
    have := List.all_eq_true.mp hroom t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at this
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, u, hu, f⟩ := this
    exact ⟨a, b, c, d, e, u, hu, f⟩
  generalize hgone : (ownSlots L).map (fun t => (t * 2 ^ 24 + 8 + lenIn ls t, t * 2 ^ 24 + 8 + L.roomOf t)) = gone
  dsimp only
  have past_iff : ∀ a, pastOf gone a = true ↔ ∃ t ∈ ownSlots L, t * 2 ^ 24 + 8 + lenOf Mc t ≤ a ∧ a < t * 2 ^ 24 + 8 + L.roomOf t := fun a => by
    unfold pastOf; rw [← hgone]
    simp only [List.any_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨q, ⟨t, ht, rfl⟩, h1, h2⟩; exact ⟨t, ht, by rw [← hlen t ht]; exact h1, h2⟩
    · rintro ⟨t, ht, h1, h2⟩; exact ⟨_, ⟨t, ht, rfl⟩, by rw [hlen t ht]; exact h1, h2⟩
  refine Spec.guard fun hwin => ?_
  generalize hcut : (ownSlots L).flatMap (fun t => (List.range ((X.T.acct t).dlen - lenIn ls t)).map fun i => t * 2 ^ 24 + 8 + lenIn ls t + i) = cut
  refine Spec.guard fun hclear => Spec.pure ⟨rfl, fun a => if pastOf gone a then 0 else Mc a, ?_, ?_, ?_⟩
  · unfold settle
    rw [if_pos]
    · congr 1
      funext a
      have : (L.slots.any fun s => s.dup.isNone && s.use.t * 2 ^ 24 + 8 + lenOf Mc s.use.t ≤ a && a < s.use.t * 2 ^ 24 + 8 + L.roomOf s.use.t) = pastOf gone a := by
        rw [Bool.eq_iff_iff, past_iff, ← Array.any_toList, List.any_eq_true]
        constructor
        · rintro ⟨s, hs, hp⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hp
          exact ⟨_, mem_ownSlots.mpr ⟨s, hs, hp.1.1, rfl⟩, hp.1.2, hp.2⟩
        · rintro ⟨t, ht, h1, h2⟩
          obtain ⟨s, hs, hd, rfl⟩ := mem_ownSlots.mp ht
          exact ⟨s, hs, by simp [hd, h1, h2]⟩
      simp only [this]
    · rw [← Array.all_toList, List.all_eq_true]
      intro s hs
      cases hd : s.dup with
      | some i => simp
      | none =>
        have ht := mem_ownSlots.mpr ⟨s, hs, hd, rfl⟩
        have := (hr _ ht).1
        rw [hlen _ ht] at this
        simpa using this
  · -- the cells
    have map1 : ∀ a, (bif τ.fixed.all (fun a c => !pastOf gone a || c == .k 0) then τ.fixed else τ.fixed.map fun a c => bif pastOf gone a then .k 0 else c)[a]? =
        (τ.fixed[a]?).map fun c => bif pastOf gone a then .k 0 else c := fun a => by
      cases hall : τ.fixed.all (fun a c => !pastOf gone a || c == .k 0) with
      | true =>
        rw [cond_true]
        rw [Std.HashMap.all_eq_true_iff_forall_mem_getElem] at hall
        cases hq : τ.fixed[a]? with
        | none => rfl
        | some c =>
          obtain ⟨hin, e⟩ := Std.HashMap.getElem?_eq_some_iff.mp hq
          have := hall a hin
          rw [e] at this
          simp only [Option.map_some]
          by_cases hp : pastOf gone a = true
          · simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq] at this
            rw [this]; simp
          · simp [hp]
      | false => rw [cond_false, Std.HashMap.getElem?_map]
    have get : ∀ a, (cut.foldl (fun m a => bif pastOf gone a then m.insert a (.k 0) else m)
        (bif τ.fixed.all (fun a c => !pastOf gone a || c == .k 0) then τ.fixed else τ.fixed.map fun a c => bif pastOf gone a then .k 0 else c))[a]? =
        if a ∈ cut ∧ pastOf gone a = true then some (.k 0) else (τ.fixed[a]?).map fun c => bif pastOf gone a then .k 0 else c := fun a => by rw [fold_insert, map1]
    have winPast : ∀ w b, InWin X.wins w b → X.wins[w]!.fixedAt = false → pastOf gone (atx b (X.wins[w]!.d.val E)) = false := fun w b hw hf => by
      have hz := hw.at hX
      have := Array.all_eq_true.mp hwin w hw.1
      rw [← getElem!_pos X.wins w hw.1, hf, Bool.false_or, List.all_eq_true] at this
      unfold pastOf; rw [← Bool.not_eq_true, List.any_eq_true]
      rintro ⟨q, hq, hp⟩
      have g := this q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at g hp
      omega
    refine ⟨fun a c hc => ?_, fun a v c hc => ?_, fun a => ?_⟩
    · rw [get] at hc
      split at hc
      · rename_i hq
        cases hc
        exact ⟨by simp [Cell.Is, hq.2], trivial, by simpa using List.all_eq_true.mp hclear a hq.1⟩
      · obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.mp hc
        have := h.fix a c0 h0
        by_cases hp : pastOf gone a = true
        · exact ⟨by simp [Cell.Is, hp], by simp [hp, Cell.Ok], this.2.2⟩
        · simp only [hp, if_false, Bool.false_eq_true]; exact this
    · obtain ⟨h1, h2, w, hw, hv, hwr, hf⟩ := h.mov a v c hc
      refine ⟨?_, h2, w, hw, hv, hwr, hf⟩
      have hp := winPast w a hw hf
      rw [← hw.rep_at hX, hv] at hp
      rw [hp]; exact h1
    · by_cases hp : pastOf gone a = true
      · obtain ⟨t, ht, h1, h2⟩ := (past_iff a).mp hp
        by_cases hd : a < t * 2 ^ 24 + 8 + (X.T.acct t).dlen
        · refine .inr (.inl ⟨.k 0, ?_⟩)
          have hin : a ∈ cut := by
            rw [← hcut, List.mem_flatMap]
            refine ⟨t, ht, List.mem_map.mpr ⟨a - (t * 2 ^ 24 + 8 + lenIn ls t), List.mem_range.mpr ?_, ?_⟩⟩ <;> rw [hlen t ht] <;> omega
          rw [get, if_pos ⟨hin, hp⟩]
        · refine .inl ?_
          have hk : X.T.known a = some 0 := by
            obtain ⟨-, -, r3, r4, r5, -⟩ := hr t ht
            have e1 : a / 2 ^ 24 = t := by omega
            have e2 : a % 2 ^ 24 = a - t * 2 ^ 24 := by omega
            unfold FissionCert.Shape.known
            simp only [e1, e2]
            rw [if_neg (by omega), if_pos ⟨r4, by omega⟩]
          simp [FissionCert.Shape.start, hk, hp]
      · rcases h.rest a with g | ⟨c, g⟩ | g
        · exact .inl (by simpa [hp] using g)
        · exact .inr (.inl ⟨c, by rw [get, if_neg (fun q => hp q.2), g]; simp [hp]⟩)
        · exact .inr (.inr g)
  · intro a hne
    by_cases hp : pastOf gone a = true
    · obtain ⟨t, ht, h1, h2⟩ := (past_iff a).mp hp
      obtain ⟨-, r2, -, -, -, u, hu, rfl⟩ := hr t ht
      have g1 : u.t * 2 ^ 24 + 8 ≤ a := Nat.le_trans (Nat.le_add_right _ _) h1
      have g2 : a < u.t * 2 ^ 24 + 8 + lim u.t := Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left r2 _)
      exact mem_pieces hu (u.t * 2 ^ 24 + 8, lim u.t) (by simp [piecesOf]) ⟨g1, g2⟩
    · simp [hp] at hne

end

end Trjitt.Decompile.FissionCert
