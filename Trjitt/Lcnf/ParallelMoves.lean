import Std.Data.HashSet.Lemmas
import Trjitt.AxiomGate

/-!
# Parallel moves

`schedule tmp ps` orders the simultaneous assignment `d := s` for all pairs `(d, s)` of `ps` into
a sequence of single moves. A source may be read by several destinations. One temporary `tmp` is
enough: it is written only when every remaining destination is still a source, and then it holds
the last value nobody else holds until that cycle has been closed.

* `schedule_spec`: the moves perform the assignment and change nothing but the destinations and
  `tmp`.
* `schedule_isSome`: for distinct destinations and an unused `tmp` a schedule exists.
* `schedule_dst` and `schedule_src`: what the moves write and read.

`Trjitt.Lcnf.LowerToSbpf` uses it for jumps to join points and for loop entries, where a location is a
register or a word of the stack frame.
-/

namespace Trjitt.Lcnf.ParallelMoves

abbrev Slot := Nat

/-- `mov dst src` copies the content of `src` into `dst`. -/
inductive MoveOp where
  | mov (dst src : Slot)
  deriving Repr, DecidableEq, Inhabited

/-- Whether some pair of `ps` reads `d`. -/
def isSource (d : Slot) (ps : List (Slot × Slot)) : Bool := ps.any fun p => p.2 == d

/-- The pairs of `ps` with every read of `d` turned into a read of `t`. -/
def retarget (d t : Slot) (ps : List (Slot × Slot)) : List (Slot × Slot) :=
  ps.map fun p => (p.1, if p.2 == d then t else p.2)

/-! Index the sources once per elimination step. The allocator uses registers
and up to 512 stack slots. Use a dense table for that range and a hash set
for sparse external slot numbers, so a large identifier cannot force a
large allocation. The proof covers arbitrary inputs, including duplicates. -/

private def countSources (a : Array Nat) : List (Slot × Slot) → Array Nat
  | [] => a
  | p :: rest => countSources (a.modify p.2 (· + 1)) rest

private theorem countSources_pos (a : Array Nat) (ps : List (Slot × Slot)) (d : Slot)
    (hd : d < a.size) :
    ((countSources a ps)[d]?.getD 0 != 0) = ((a[d] != 0) || isSource d ps) := by
  induction ps generalizing a with
  | nil => simp [countSources, isSource, hd]
  | cons p ps ih =>
    rw [countSources, ih _ (by simpa using hd)]
    by_cases he : p.2 = d
    · simp [Array.getElem_modify, he, isSource]
    · simp [Array.getElem_modify, he, beq_false_of_ne he, isSource]

private def findFree (ps : List (Slot × Slot)) : Option (Slot × Slot) :=
  ps.find? fun p => !isSource p.1 ps

private def findFreeIndexed (ps : List (Slot × Slot)) : Option (Slot × Slot) :=
  let n := ps.foldl (fun m p => max m (p.2 + 1)) 0
  if n ≤ 522 + ps.length then
    let counts := countSources (Array.replicate n 0) ps
    ps.find? fun p => !(p.1 < n && counts[p.1]?.getD 0 != 0)
  else
    let sources := Std.HashSet.ofList (ps.map Prod.snd)
    ps.find? fun p => !sources.contains p.1

private theorem source_bound (ps : List (Slot × Slot)) (m : Nat) :
    m ≤ ps.foldl (fun n p => max n (p.2 + 1)) m ∧
    ∀ p ∈ ps, p.2 < ps.foldl (fun n p => max n (p.2 + 1)) m := by
  induction ps generalizing m with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h, hp⟩ := ih (max m (p.2 + 1))
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨by omega, fun q hq => ?_⟩
    rcases hq with rfl | hq
    · exact Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_right _ _) h)
    · exact hp q hq

@[csimp] theorem findFree_eq_indexed : findFree = findFreeIndexed := by
  funext ps
  unfold findFree findFreeIndexed
  generalize hn : ps.foldl (fun (m : Nat) (p : Slot × Slot) => max m (p.2 + 1)) 0 = n
  dsimp only
  split
  · congr 1
    funext p
    by_cases h : p.1 < n
    · have hc := countSources_pos (Array.replicate n 0) ps p.1 (by simpa using h)
      simp at hc
      simp [h, hc]
    · have ha : isSource p.1 ps = false := by
        apply Bool.eq_false_iff.mpr
        intro hs
        obtain ⟨q, hq, he⟩ := List.any_eq_true.mp hs
        have hq' := (source_bound ps 0).2 q hq
        rw [hn, beq_iff_eq.mp he] at hq'
        exact h hq'
      simp [ha, h]
  · congr 1
    funext p
    have hs : (Std.HashSet.ofList (ps.map Prod.snd)).contains p.1 = isSource p.1 ps := by
      apply Bool.eq_iff_iff.mpr
      simp [isSource, List.any_eq_true]
    rw [hs]

#trjitt_verify_axioms Trjitt.Lcnf.ParallelMoves.findFree_eq_indexed

/-- The moves for `ps`, in at most `fuel` steps: a pair whose destination no pair reads is moved
    and dropped; when there is none, the first destination is saved in `tmp`. -/
def scheduleGo (tmp : Slot) : Nat → List (Slot × Slot) → Option (List MoveOp)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, p0 :: rest =>
    match findFree (p0 :: rest) with
    | some p =>
      (scheduleGo tmp fuel ((p0 :: rest).filter fun q => q.1 != p.1)).map (.mov p.1 p.2 :: ·)
    | none =>
      if isSource tmp (p0 :: rest) then none
      else (scheduleGo tmp fuel (retarget p0.1 tmp (p0 :: rest))).map (.mov tmp p0.1 :: ·)

/-- The moves for the simultaneous assignment `ps`. Pairs `(d, d)` need none. -/
def schedule (tmp : Slot) (ps : List (Slot × Slot)) : Option (List MoveOp) :=
  let qs := ps.filter fun p => p.1 != p.2
  scheduleGo tmp (2 * qs.length + 1) qs

/-- The effect of one move on the contents of the slots. -/
def execMove {α : Type} (σ : Slot → α) : MoveOp → Slot → α
  | .mov d s => fun k => if k = d then σ s else σ k

/-- The effect of a sequence of moves. -/
def execMoves {α : Type} : List MoveOp → (Slot → α) → Slot → α
  | [], σ => σ
  | m :: ms, σ => execMoves ms (execMove σ m)

theorem isSource_false {d : Slot} {ps : List (Slot × Slot)} (h : isSource d ps = false) :
    ∀ p ∈ ps, p.2 ≠ d := by
  intro p hp he
  have : isSource d ps = true := List.any_eq_true.mpr ⟨p, hp, by simp [he]⟩
  rw [h] at this; cases this

theorem isSource_true {d : Slot} {ps : List (Slot × Slot)} (h : isSource d ps = true) :
    d ∈ ps.map Prod.snd := by
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨p, hp, by simpa using he⟩

private theorem retarget_fst (d t : Slot) (ps : List (Slot × Slot)) :
    (retarget d t ps).map Prod.fst = ps.map Prod.fst := by
  simp [retarget, List.map_map, Function.comp_def]

private theorem eq_of_nodup_fst {ps : List (Slot × Slot)} (hnd : (ps.map Prod.fst).Nodup)
    {p q : Slot × Slot} (hp : p ∈ ps) (hq : q ∈ ps) (h : p.1 = q.1) : p = q := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd h.symm (hnd.1 q hq')
    · exact absurd h (hnd.1 p hp')
    · exact ih hnd.2 hp' hq'

private theorem nodup_filter_fst {ps : List (Slot × Slot)} (hnd : (ps.map Prod.fst).Nodup)
    (f : Slot × Slot → Bool) : ((ps.filter f).map Prod.fst).Nodup :=
  hnd.sublist (List.filter_sublist.map _)

private theorem scheduleGo_spec {α : Type} (tmp : Slot) :
    ∀ (fuel : Nat) (ps : List (Slot × Slot)) (ops : List MoveOp) (σ : Slot → α),
      (ps.map Prod.fst).Nodup → tmp ∉ ps.map Prod.fst →
      scheduleGo tmp fuel ps = some ops →
      (∀ p ∈ ps, execMoves ops σ p.1 = σ p.2) ∧
      ∀ k, k ∉ ps.map Prod.fst → k ≠ tmp → execMoves ops σ k = σ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro ps ops σ _ _ h
    cases ps with
    | nil => simp only [scheduleGo, Option.some.injEq] at h; subst h; exact ⟨nofun, fun _ _ _ => rfl⟩
    | cons _ _ => cases h
  | succ fuel ih =>
    intro ps ops σ hnd htmp h
    cases ps with
    | nil => simp only [scheduleGo, Option.some.injEq] at h; subst h; exact ⟨nofun, fun _ _ _ => rfl⟩
    | cons p0 rest =>
      simp only [scheduleGo, findFree] at h
      generalize hps : p0 :: rest = ps at h hnd htmp
      split at h
      · rename_i p hfind
        have hp : p ∈ ps := List.mem_of_find?_eq_some hfind
        have hfree := List.find?_some hfind
        simp only [Bool.not_eq_true'] at hfree
        obtain ⟨ops', hops', rfl⟩ := Option.map_eq_some_iff.mp h
        have hsub : ∀ k, k ∉ ps.map Prod.fst →
            k ∉ (ps.filter fun q => q.1 != p.1).map Prod.fst := fun k hk hm => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
          exact hk (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
        obtain ⟨h1, h2⟩ := ih _ ops' (execMove σ (.mov p.1 p.2)) (nodup_filter_fst hnd _)
          (hsub tmp htmp) hops'
        have hpd : p.1 ∉ (ps.filter fun q => q.1 != p.1).map Prod.fst := fun hm => by
          obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
          have := (List.mem_filter.mp hq).2
          simp [he] at this
        have hpt : p.1 ≠ tmp := fun he => htmp (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        refine ⟨fun q hq => ?_, fun k hk hkt => ?_⟩
        · by_cases he : q.1 = p.1
          · obtain rfl := eq_of_nodup_fst hnd hq hp he
            exact (h2 _ hpd hpt).trans (by simp [execMove])
          · refine (h1 q (List.mem_filter.mpr ⟨hq, by simpa using he⟩)).trans ?_
            simp [execMove, isSource_false hfree q hq]
        · refine (h2 k (hsub k hk) hkt).trans ?_
          have : k ≠ p.1 := fun he => hk (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          simp [execMove, this]
      · split at h
        · cases h
        · rename_i hns
          obtain ⟨ops', hops', rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨h1, h2⟩ := ih _ ops' (execMove σ (.mov tmp p0.1)) (by rwa [retarget_fst])
            (by rwa [retarget_fst]) hops'
          refine ⟨fun q hq => ?_, fun k hk hkt => ?_⟩
          · refine (h1 (q.1, if q.2 == p0.1 then tmp else q.2)
              (List.mem_map.mpr ⟨q, hq, rfl⟩)).trans ?_
            by_cases he : q.2 = p0.1
            · simp [execMove, he]
            · simp [execMove, he, isSource_false (by simpa using hns) q hq]
          · refine (h2 k (by rwa [retarget_fst]) hkt).trans ?_
            simp [execMove, hkt]

/-- The scheduled moves perform the assignment, and change only its destinations and `tmp`. -/
theorem schedule_spec {α : Type} {tmp : Slot} {ps : List (Slot × Slot)} {ops : List MoveOp}
    (hnd : (ps.map Prod.fst).Nodup) (htmp : tmp ∉ ps.map Prod.fst)
    (h : schedule tmp ps = some ops) (σ : Slot → α) :
    (∀ p ∈ ps, execMoves ops σ p.1 = σ p.2) ∧
    ∀ k, k ∉ ps.map Prod.fst → k ≠ tmp → execMoves ops σ k = σ k := by
  have hsub : ∀ k, k ∉ ps.map Prod.fst →
      k ∉ (ps.filter fun p => p.1 != p.2).map Prod.fst := fun k hk hm => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact hk (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
  obtain ⟨h1, h2⟩ := scheduleGo_spec tmp _ _ ops σ (nodup_filter_fst hnd _) (hsub tmp htmp) h
  refine ⟨fun p hp => ?_, fun k hk hkt => h2 k (hsub k hk) hkt⟩
  by_cases he : p.1 = p.2
  · refine (h2 p.1 (fun hm => ?_) fun ht => htmp (ht ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)).trans (by rw [he])
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
    obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
    obtain rfl := eq_of_nodup_fst hnd hq1 hp hqe
    simp [he] at hq2
  · exact h1 p (List.mem_filter.mpr ⟨hp, by simpa using he⟩)

private theorem scheduleGo_mem (tmp : Slot) (D S : Slot → Prop) (hDS : ∀ k, D k → S k)
    (hDt : D tmp) :
    ∀ (fuel : Nat) (ps : List (Slot × Slot)) (ops : List MoveOp),
      (∀ p ∈ ps, D p.1 ∧ S p.2) → scheduleGo tmp fuel ps = some ops →
      ∀ d s, MoveOp.mov d s ∈ ops → D d ∧ S s := by
  intro fuel
  induction fuel with
  | zero =>
    intro ps ops _ h
    cases ps with
    | nil => simp only [scheduleGo, Option.some.injEq] at h; subst h; nofun
    | cons _ _ => cases h
  | succ fuel ih =>
    intro ps ops hps h d s hm
    cases ps with
    | nil => simp only [scheduleGo, Option.some.injEq] at h; subst h; cases hm
    | cons p0 rest =>
      simp only [scheduleGo, findFree] at h
      split at h
      · rename_i p hfind
        obtain ⟨ops', hops', rfl⟩ := Option.map_eq_some_iff.mp h
        rcases List.mem_cons.mp hm with he | hm
        · cases he; exact hps p (List.mem_of_find?_eq_some hfind)
        · exact ih _ ops' (fun q hq => hps q (List.mem_filter.mp hq).1) hops' d s hm
      · split at h
        · cases h
        · obtain ⟨ops', hops', rfl⟩ := Option.map_eq_some_iff.mp h
          rcases List.mem_cons.mp hm with he | hm
          · cases he; exact ⟨hDt, hDS _ (hps p0 (List.mem_cons_self ..)).1⟩
          · refine ih _ ops' (fun q hq => ?_) hops' d s hm
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
            refine ⟨(hps r hr).1, ?_⟩
            dsimp only
            split
            · exact hDS _ hDt
            · exact (hps r hr).2

/-- What the moves write and read stays inside any sets that hold the destinations, the sources
    and `tmp`. -/
theorem schedule_mem {tmp : Slot} {ps : List (Slot × Slot)} {ops : List MoveOp} (D S : Slot → Prop)
    (hDS : ∀ k, D k → S k) (hDt : D tmp) (hps : ∀ p ∈ ps, D p.1 ∧ S p.2)
    (h : schedule tmp ps = some ops) {d s : Slot} (hm : MoveOp.mov d s ∈ ops) : D d ∧ S s :=
  scheduleGo_mem tmp D S hDS hDt _ _ ops (fun p hp => hps p (List.mem_filter.mp hp).1) h d s hm

/-- Every list without repetitions fits into a list that holds its elements. -/
private theorem length_le_of_nodup_subset : ∀ {xs ys : List Nat}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
    xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, h => by
    simp only [List.nodup_cons] at hnd
    have hx : x ∈ ys := h x (List.mem_cons_self ..)
    have h' : xs.length ≤ (ys.erase x).length :=
      length_le_of_nodup_subset hnd.2 fun y hy =>
        (List.mem_erase_of_ne (fun he : y = x => hnd.1 (he ▸ hy))).mpr (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at h'
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

private theorem scheduleGo_isSome (tmp : Slot) :
    ∀ (fuel : Nat) (ps : List (Slot × Slot)), (ps.map Prod.fst).Nodup → tmp ∉ ps.map Prod.fst →
      2 * ps.length + (if isSource tmp ps then 0 else 1) ≤ fuel →
      (scheduleGo tmp fuel ps).isSome = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro ps _ _ h
    cases ps with
    | nil => rfl
    | cons _ _ => simp only [List.length_cons] at h; omega
  | succ fuel ih =>
    intro ps hnd htmp hf
    cases ps with
    | nil => rfl
    | cons p0 rest =>
      simp only [scheduleGo, findFree]
      generalize hps : p0 :: rest = ps at hf hnd htmp
      have hp0 : p0 ∈ ps := hps ▸ List.mem_cons_self ..
      split
      · rename_i p hfind
        have hp : p ∈ ps := List.mem_of_find?_eq_some hfind
        have hlen : (ps.filter fun q => q.1 != p.1).length < ps.length := by
          have := List.length_filter_lt_length_iff_exists (l := ps) (p := fun q => q.1 != p.1)
          exact this.mpr ⟨p, hp, by simp⟩
        rw [Option.isSome_map]
        refine ih _ (nodup_filter_fst hnd _) (fun hm => ?_) ?_
        · obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
          exact htmp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, he⟩)
        · split <;> omega
      · rename_i hfind
        have hall : ∀ d ∈ ps.map Prod.fst, d ∈ ps.map Prod.snd := fun d hd => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
          have := List.find?_eq_none.mp hfind q hq
          exact isSource_true (by simpa using this)
        split
        · rename_i hs
          have := length_le_of_nodup_subset (xs := tmp :: ps.map Prod.fst)
            (List.nodup_cons.mpr ⟨htmp, hnd⟩) (ys := ps.map Prod.snd) fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact isSource_true hs
              · exact hall x hx
          simp only [List.length_cons, List.length_map] at this; omega
        · rename_i hs
          rw [Option.isSome_map]
          refine ih _ (by rwa [retarget_fst]) (by rwa [retarget_fst]) ?_
          have hsrc : isSource tmp (retarget p0.1 tmp ps) = true := by
            obtain ⟨q, hq, he⟩ := List.mem_map.mp (hall p0.1 (List.mem_map.mpr ⟨p0, hp0, rfl⟩))
            exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [he]⟩
          have hlen : (retarget p0.1 tmp ps).length = ps.length := by simp [retarget]
          rw [hsrc, hlen]
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hf ⊢
          omega

/-- Distinct destinations and a temporary that is none of them always have a schedule. -/
theorem schedule_isSome {tmp : Slot} {ps : List (Slot × Slot)}
    (hnd : (ps.map Prod.fst).Nodup) (htmp : tmp ∉ ps.map Prod.fst) :
    (schedule tmp ps).isSome = true := by
  refine scheduleGo_isSome tmp _ _ (nodup_filter_fst hnd _) (fun hm => ?_) (by split <;> omega)
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
  exact htmp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, he⟩)

#trjitt_verify_axioms Trjitt.Lcnf.ParallelMoves.schedule_spec
#trjitt_verify_axioms Trjitt.Lcnf.ParallelMoves.schedule_isSome

-- A swap beside a rotation of three whose value is also copied: one temporary, reused.
#guard
  let ps := [(0, 1), (1, 0), (2, 3), (3, 4), (4, 2), (5, 2), (6, 6)]
  match schedule 8 ps with
  | some ops => ps.all (fun p => execMoves ops (fun k => k) p.1 == p.2) && ops.length == 8
  | none => false

end Trjitt.Lcnf.ParallelMoves
