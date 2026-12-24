import Trjitt.Decompile.FissionTapeCert
import Trjitt.Decompile.FissionTapeProgram
import Trjitt.ArenaSlabs

/-!
# A certified tape does what the programs do

`certifyFissionTape_sound`: on every state of the accounts where the guards of an accepted tape
hold, the programs run to their ends, leave the accounts' memory the tape leaves, and take the
units the tape says; or the last of them returns the recorded error, and the tape stores nothing.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData setRgn)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## The world at another instruction -/

/-! ## The instructions of a transaction -/

section
variable {E : World} {X : XEnv} {δ : Nat → Int} {c0 : Int}

theorem ixCells_ok {T : FissionCert.Shape} {i : Nat} {x : Ix} (hx : T.ixs[i]? = some x) : DataIs E X (ixCells i x) (T.ixByte E.M i) := fun j hj => by
  have hd : T.ixs.getD i default = x := by rw [Array.getD_eq_getD_getElem?, hx]; rfl
  have hc : (ixCells i x)[j] = if x.vary.any fun v => v.1 ≤ j ∧ j < v.1 + v.2 then .src (ixAt i + j) else .k (x.data.get! j) := by simp [ixCells]
  rw [hc]
  unfold FissionCert.Shape.ixByte
  simp only [hd]
  split
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, trivial⟩

theorem keepX_spec (hX : XOk E X δ) (τ : XSt) : Spec E (keepX X τ) fun τ' => charge E τ' = charge E τ ∧
    ∀ Mc rt, AcctRel E X τ.fixed τ.moved Mc → RetVal E X.wins τ rt → ∃ M', X.T.keep Mc rt = some M' ∧ AcctRel E X τ'.fixed τ'.moved M' := by
  unfold keepX FissionCert.Shape.keep
  cases X.T.ret with
  | none => exact Spec.pure ⟨rfl, fun Mc rt hA _ => ⟨Mc, rfl, hA⟩⟩
  | some q =>
    obtain ⟨n, p⟩ := q
    dsimp only
    split
    · rename_i cs hcs
      refine Spec.guard fun hg t a t' e ok => ⟨(setAcct_only _ _ _ t a t' e ok).charge, fun Mc rt hA hR => ?_⟩
      obtain ⟨r1, r2, r3⟩ := hR cs hcs
      refine ⟨putRet Mc rt.1, if_pos ⟨hg.1, by rw [r1, hg.2.1], by rw [r3, hg.2.2]⟩, ?_⟩
      have := (setAcct_spec hX hA retAt cs (b := fun i => rt.1.get! i) r2 t a t' e ok).2
      rwa [← r1] at this
    · exact Spec.fail

/-- **The instructions, one after the other.** -/
theorem runAll_spec (hX : XOk E X δ) (hC : CallsOk E X) (hP : E.Ps = X.Ps) (hD : Distinct X.T E.M) (h0 : c0 < 2 ^ 40) {base : Handlers}
    (hB : ∀ P ∈ X.Ps, ∀ n, BaseOk X.T E.M P (base P n)) {n : Nat} (hn : c0 ≤ n) (code : UInt64) :
    ∀ (xs : List Ix) (i : Nat) (τ : XSt), (∀ j, xs[j]? = X.T.ixs[i + j]?) → Spec E (runAll X code i xs τ) fun r => charge E τ ≤ charge E r.2 ∧ ((charge E r.2 : Int) ≤ c0 →
      ∀ Mc, AcctRel E X τ.fixed τ.moved Mc →
        (r.1 = true ∧ ∃ Mf, runIxs X.T E.M X.Ps base n i xs Mc (c0 - charge E τ) = some (.done Mf (c0 - charge E r.2)) ∧ AcctRel E X r.2.fixed r.2.moved Mf) ∨
          (r.1 = false ∧ code ≠ 0 ∧ ∃ k, runIxs X.T E.M X.Ps base n i xs Mc (c0 - charge E τ) = some (.failed k code (c0 - charge E r.2)))) := by
  intro xs
  induction xs with
  | nil => intro i τ _; exact Spec.pure ⟨Nat.le_refl _, fun _ Mc hA => .inl ⟨rfl, Mc, by rw [runIxs], hA⟩⟩
  | cons x xs ih =>
    intro i τ hx
    unfold runAll
    have hxi : X.T.ixs[i]? = some x := by have := hx 0; simpa using this.symm
    have hrun : Spec E (program X stepLimit (10 - X.T.depth) (some (X.T.top i)) (fun _ => 2 ^ 24 - 8) x.pid (x.accts.toList.map X.T.useOf) (ixCells i x) τ) fun r =>
        charge E τ ≤ charge E r.2 ∧ ((charge E r.2 : Int) ≤ c0 → ∀ Mc, AcctRel E X τ.fixed τ.moved Mc →
          Ends E X c0 false (fun _ => 2 ^ 24 - 8) (x.accts.toList.map X.T.useOf) Mc
            (runProgram X.T E.M X.Ps base n (10 - X.T.depth) (fun _ => 2 ^ 24 - 8) x.pid (x.accts.toList.map X.T.useOf) (X.T.top i) (X.T.ixByte E.M i) (ixCells i x).length Mc (c0 - charge E τ)) r) :=
      fun t a t' e ok => ⟨program_grows _ _ _ _ _ _ _ t a t' e ok, fun hc Mc hA =>
        program_spec hX hC hP hD h0 hB hn (10 - X.T.depth) (some (X.T.top i)) _ _ _ _ τ Mc (X.T.top i) (X.T.ixByte E.M i) (.inl rfl) (ixCells_ok hxi) hA t a t' e ok hc⟩
    refine Spec.bind hrun fun r hr => Spec.ite (fun hz => Spec.bind (keepX_spec hX r.2) fun τ2 hk => ?_) fun hz => Spec.guard fun hcode => Spec.pure ⟨hr.1, fun hc Mc hA => .inr ⟨rfl, by rw [← hcode]; exact hz, i, ?_⟩⟩
    · obtain ⟨hk1, hk2⟩ := hk
      refine (ih (i + 1) τ2 fun j => by have := hx (j + 1); rw [List.getElem?_cons_succ] at this; rw [this]; congr 1; omega).mono fun q hq => ⟨by omega, fun hc Mc hA => ?_⟩
      obtain ⟨M1, rt, e1, e2, e3, -⟩ := (hr.2 (by omega) Mc hA).1 hz
      obtain ⟨M', k1, k2⟩ := hk2 M1 rt e2 e3
      have hstep : runIxs X.T E.M X.Ps base n i (x :: xs) Mc (c0 - charge E τ) = runIxs X.T E.M X.Ps base n (i + 1) xs M' (c0 - charge E τ2) := by
        rw [runIxs]
        rw [show (ixCells i x).length = x.data.size by simp [ixCells]] at e1
        rw [e1]
        dsimp only
        rw [k1, hk1]
      rw [hstep]
      exact hq.2 hc M' k2
    · have e1 := (hr.2 hc Mc hA).2 hz
      rw [runIxs]
      rw [show (ixCells i x).length = x.data.size by simp [ixCells]] at e1
      rw [e1, hcode]

end

/-- Where a store goes. -/
def StoreAt.addr (E : World) (X : XEnv) (s : StoreAt) : Nat :=
  match s.win with
  | none => s.a
  | some w => atx s.a (X.wins[w]!.d.val E)

def StoreAt.Ok (X : XEnv) (s : StoreAt) : Prop :=
  ∀ w, s.win = some w → w < X.wins.size ∧ X.wins[w]!.lo ≤ s.a ∧ s.a + s.w.bytes.toNat ≤ X.wins[w]!.hi ∧ X.wins[w]!.fixedAt = false

section
variable {Ps : Array Prog} {t : FissionTape} {M : Mem} {E : World} {X : XEnv} {δ : Nat → Int}

theorem fixed_at (h : WinsOk E X.wins δ) {w a : Nat} (hw : w < X.wins.size) (h1 : X.wins[w]!.lo ≤ a) (h2 : a ≤ X.wins[w]!.hi)
    (hf : X.wins[w]!.fixedAt = true) : atx a (X.wins[w]!.d.val E) = a := by
  have hW := h.ok w hw
  have := hW.at h1 h2
  have := hW.low
  have := hW.high
  unfold Win.fixedAt at hf
  simp only [decide_eq_true_eq] at hf
  omega

theorem stores_spec {fin : TSt} (hW : WinsOk E X.wins δ) {vals : Array Atom} (hv : ∀ k, k < vals.size → (opnd vals k).val E = fin.vals.getD k 0) :
    ∀ (l : List FissionOp) (s : TSt) (ss : List StoreAt), trun Ps t M l s = some fin → s.vals.size + l.length ≤ vals.size →
      (∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < s.vals.size + i) → storesOf X vals l = .ok ss →
      fin.stores = (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse ++ s.stores ∧ ∀ q ∈ ss, q.Ok X := by
  intro l
  induction l with
  | nil => intro s ss h _ _ hs; cases h; cases hs; exact ⟨rfl, fun q hq => by cases hq⟩
  | cons o l ih =>
    intro s ss h hn hr hs
    have hgets := (trun_vals _ _ _ h).2
    simp only [trun, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨x, hx⟩ := tstep_vals h1
    have hsz : s1.vals.size = s.vals.size + 1 := by rw [hx]; simp
    simp only [List.length_cons] at hn
    have hr1 : ∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < s1.vals.size + i := fun i hi a ha => by
      have := hr (i + 1) (by simpa using hi) a (by simpa using ha)
      omega
    have val : ∀ a ∈ o.refs, s.v a = (opnd vals a).val E := fun a ha => by
      have h0 : a < s.vals.size := by simpa using hr 0 (by simp) a (by simpa using ha)
      rw [hv a (by omega), hgets a h0]
      rfl
    have go := ih s1
    cases o <;> simp only [storesOf] at hs
    case store w a at' =>
      simp only [tstep, Option.some.injEq] at h1
      cases hl : storesOf X vals l with
      | error e => rw [hl] at hs; cases hs
      | ok ss1 =>
        rw [hl] at hs
        cases hs
        obtain ⟨g1, g2⟩ := go ss1 h2 (by omega) hr1 hl
        refine ⟨?_, fun q hq => ?_⟩
        · rw [g1, ← h1, List.map_cons, List.reverse_cons, List.append_assoc]
          simp only [StoreAt.addr, val a (by simp [FissionOp.refs])]
          rfl
        · rcases List.mem_cons.mp hq with rfl | hq
          · intro w hw; cases hw
          · exact g2 q hq
    case storex w a b at' =>
      simp only [tstep, Option.some.injEq] at h1
      split at hs
      · rename_i w' hf
        have hf1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hf2 := List.find?_some hf
        simp only [decide_eq_true_eq] at hf2
        cases hl : storesOf X vals l with
        | error e => rw [hl] at hs; cases hs
        | ok ss1 =>
          rw [hl] at hs
          cases hs
          obtain ⟨g1, g2⟩ := go ss1 h2 (by omega) hr1 hl
          refine ⟨?_, fun q hq => ?_⟩
          · rw [g1, ← h1, List.map_cons, List.reverse_cons, List.append_assoc]
            congr 1
            simp only [StoreAt.addr, val a (by simp [FissionOp.refs]), val b (by simp [FissionOp.refs]), List.singleton_append]
            congr 2
            cases hfx : X.wins[w']!.fixedAt with
            | true => simp only [if_true]; rw [← hf2.1]; exact fixed_at hW hf1 hf2.2.1 (by omega) hfx
            | false => simp only [Bool.false_eq_true, if_false]; rw [hf2.1]
          · rcases List.mem_cons.mp hq with rfl | hq
            · intro w0 hw
              dsimp only at hw
              split at hw
              · cases hw
              · rename_i hfx
                cases hw
                exact ⟨hf1, hf2.2.1, hf2.2.2.1, by simpa using hfx⟩
            · exact g2 q hq
      · cases hs
    all_goals
      have hst : s1.stores = s.stores := by
        simp only [tstep, TSt.push] at h1
        repeat' split at h1
        all_goals first | (cases h1; done) | (cases h1; rfl)
      rw [← hst]
      exact go ss h2 (by omega) hr1 hs

/-- The units a tape gives. -/
theorem units_spec {fin : TSt} : ∀ (l : List FissionOp) (s : TSt) (u0 : Option Nat) (u : Nat), trun Ps t M l s = some fin →
    (∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < s.vals.size + i) → (∀ a, u0 = some a → s.units = fin.vals.getD a 0 ∧ a < fin.vals.size) →
    unitsAt l u0 = some u → fin.units = fin.vals.getD u 0 ∧ u < fin.vals.size := by
  intro l
  induction l with
  | nil => intro s u0 u h _ h0 hu; cases h; exact h0 u hu
  | cons o l ih =>
    intro s u0 u h hr h0 hu
    obtain ⟨hsize, hgets⟩ := trun_vals _ _ _ h
    simp only [trun, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨x, hx⟩ := tstep_vals h1
    have hsz : s1.vals.size = s.vals.size + 1 := by rw [hx]; simp
    have hr1 : ∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < s1.vals.size + i := fun i hi a ha => by
      have := hr (i + 1) (by simpa using hi) a (by simpa using ha)
      omega
    cases o <;> simp only [unitsAt] at hu
    case out a slot =>
      simp only [tstep, Option.some.injEq] at h1
      refine ih s1 _ u h2 hr1 (fun b hb => ?_) hu
      have ha : a < s.vals.size := by simpa using hr 0 (by simp) a (by simp [FissionOp.refs])
      split at hb
      · rename_i e
        cases hb
        refine ⟨?_, by omega⟩
        rw [← h1, hgets _ ha]
        simp [e, TSt.push, TSt.v]
      · rename_i e
        have := h0 b hb
        rw [← h1]
        simpa [e, TSt.push] using this
    all_goals
      have hst : s1.units = s.units := by
        simp only [tstep, TSt.push] at h1
        repeat' split at h1
        all_goals first | (cases h1; done) | (cases h1; rfl)
      exact ih s1 u0 u h2 hr1 (fun a ha => by rw [hst]; exact h0 a ha) hu

/-- A store that leaves what the programs left, in `Mf`. -/
def Matches (E : World) (X : XEnv) (Mf : Mem) (τ : XSt) (s : StoreAt) : Prop :=
  ∀ i, i < s.w.bytes.toNat → byteOf (s.x.val E) i = Mf (s.addr E X + i) ∧
    ∀ w, s.win = some w → InWin X.wins w (s.a + i) ∧ atx (s.a + i) (X.wins[w]!.d.val E) = s.addr E X + i ∧
      ∀ v c, τ.moved[s.a + i]? = some (v, c) → v = X.wins[w]!.rep

/-- A cell says one byte. -/
theorem is_unique {ws : Array Win} {c : Cell} {a b : UInt8} (hc : c ≠ .unk) (ha : c.Is E ws a) (hb : c.Is E ws b) : a = b := by
  cases c with
  | unk => exact absurd rfl hc
  | nd n i => exact ha.1.trans hb.1.symm
  | _ => exact Eq.trans ha hb.symm

theorem storeOk_spec (hX : XOk E X δ) {τ : XSt} {Mf : Mem} (hA : AcctRel E X τ.fixed τ.moved Mf) {s : StoreAt} (hs : s.Ok X) :
    Spec E (storeOk X τ s) fun b => b = true → Matches E X Mf τ s := by
  unfold storeOk
  dsimp only
  split
  · exact Spec.pure fun h => by cases h
  · rename_i hc
    rw [not_or] at hc
    obtain ⟨hunk, hclear⟩ := hc
    have h8 : s.w.bytes.toNat ≤ 8 := by rcases width_cases s.w with h | h | h | h <;> omega
    -- where the bytes are
    have place : ∀ i, i < s.w.bytes.toNat → ∀ w, s.win = some w → InWin X.wins w (s.a + i) ∧ atx (s.a + i) (X.wins[w]!.d.val E) = s.addr E X + i := fun i hi w hw => by
      obtain ⟨g1, g2, g3, g4⟩ := hs w hw
      have hW := hX.wins.ok w g1
      have e1 := hW.at (a := s.a) g2 (by omega)
      have e2 := hW.at (a := s.a + i) (by omega) (by omega)
      refine ⟨⟨g1, by omega, by omega⟩, ?_⟩
      unfold StoreAt.addr
      rw [hw]
      dsimp only
      omega
    have good : CellsAre E X.wins (fun i => Mf (s.addr E X + i)) 0 ((List.range s.w.bytes.toNat).map (cellOf X τ s)) := by
      intro i hi
      have hi' : i < s.w.bytes.toNat := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      unfold cellOf
      cases hw : s.win with
      | none =>
        have hcl : clearOf X false (s.a + i) = true := by
          have : (List.range s.w.bytes.toNat).all (fun i => clearOf X false (s.a + i)) = true := by
            by_cases q : (List.range s.w.bytes.toNat).all (fun i => clearOf X false (s.a + i)) = true
            · exact q
            · exact absurd ⟨hw, q⟩ hclear
          exact List.all_eq_true.mp this i (List.mem_range.mpr hi')
        have := hA.read_fixed hX hcl
        simp only [StoreAt.addr, hw]
        exact this
      | some w =>
        obtain ⟨p1, p2⟩ := place i hi' w hw
        obtain ⟨g1, g2⟩ := hA.read_win hX p1 (hs w hw).2.2.2
        rw [p2] at g1 g2
        dsimp only
        split
        · rename_i v c hm
          split
          · rename_i e
            subst e
            exact g1 c hm
          · exact ⟨trivial, trivial⟩
        · rename_i hm
          refine ⟨?_, w, p1, rfl⟩
          simp only [Cell.Is, noFrame]
          rw [p1.rep_at hX, p2]
          exact g2 hm
    have fin : (∀ i, i < s.w.bytes.toNat → byteOf (s.x.val E) i = Mf (s.addr E X + i)) → Matches E X Mf τ s := by
      intro hb i hi
      have := hb i hi
      refine ⟨this, fun w hw => ⟨(place i hi w hw).1, (place i hi w hw).2, fun v c hm => ?_⟩⟩
      by_cases e : v = X.wins[w]!.rep
      · exact e
      · refine absurd ?_ hunk
        refine List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
        unfold cellOf
        rw [hw]
        dsimp only
        rw [hm]
        simp only [e, if_false]
    refine Spec.bind Spec.table fun t ok => Spec.ite (fun hcs => Spec.pure fun _ => fin fun i hi => ?_) fun _ => ?_
    · have g1 := (good i (by simpa using hi)).1
      have g2 := wholeByte_is (F := noFrame X) hX.wins ok 12 s.x i (by omega)
      have g3 := wholeCell_is (F := noFrame X) hX.wins ok g1
      have e : wholeCell (noFrame X) t (((List.range s.w.bytes.toNat).map (cellOf X τ s))[i]'(by simpa using hi)) = wholeByte (noFrame X) t 12 s.x i := by
        have := congrArg (fun l => l[i]?) hcs.1
        simpa [hi] using this
      have hne : wholeByte (noFrame X) t 12 s.x i ≠ .unk := fun h => hcs.2 (by rw [← h]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      rw [Nat.zero_add] at g3
      rw [e] at g3
      exact is_unique hne g2 g3
    · refine Spec.bind (word_spec (F := noFrame X) hX.wins (b := fun i => Mf (s.addr E X + i)) (by simpa using h8) good) fun x hx => Spec.pure fun hxe => fin fun i hi => ?_
      have hxe : x = s.x := of_decide_eq_true hxe
      subst hxe
      have := hx i (by omega)
      rwa [if_pos (by simpa using hi)] at this

theorem storesMatch_spec (hX : XOk E X δ) {τ : XSt} {Mf : Mem} (hA : AcctRel E X τ.fixed τ.moved Mf) : ∀ ss : List StoreAt, (∀ s ∈ ss, s.Ok X) →
    Spec E (storesMatch X τ ss) fun _ => ∀ s ∈ ss, Matches E X Mf τ s := by
  intro ss
  induction ss with
  | nil => intro _; exact Spec.pure fun s hs => by cases hs
  | cons s ss ih =>
    intro h
    unfold storesMatch
    refine Spec.bind (storeOk_spec hX hA (h s (by simp))) fun b hb => Spec.guard fun hbt => (ih fun q hq => h q (List.mem_cons_of_mem _ hq)).mono fun _ g q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb hbt
    · exact g q hq

/-- The bytes some store covers. -/
def coverOf (ss : List StoreAt) : Std.HashMap (Nat × Bool) Unit := ss.foldl (init := {}) fun m s =>
  (List.range s.w.bytes.toNat).foldl (fun m i => m.insert (s.a + i, s.win.isSome) ()) m

theorem coverOf_mem {ss : List StoreAt} {q : Nat × Bool} (h : (coverOf ss).contains q = true) :
    ∃ s ∈ ss, ∃ i, i < s.w.bytes.toNat ∧ (s.a + i, s.win.isSome) = q := by
  have inner : ∀ (f : Nat → Nat × Bool) (l : List Nat) (m : Std.HashMap (Nat × Bool) Unit), (l.foldl (fun m i => m.insert (f i) ()) m).contains q = true →
      m.contains q = true ∨ ∃ i ∈ l, f i = q := by
    intro f l
    induction l with
    | nil => intro m h; exact .inl h
    | cons i l ih =>
      intro m h
      rcases ih _ h with g | ⟨j, h1, h2⟩
      · rw [Std.HashMap.contains_insert, Bool.or_eq_true] at g
        rcases g with g | g
        · exact .inr ⟨i, by simp, by simpa using g⟩
        · exact .inl g
      · exact .inr ⟨j, List.mem_cons_of_mem _ h1, h2⟩
  have outer : ∀ (l : List StoreAt) (m : Std.HashMap (Nat × Bool) Unit), (l.foldl (fun m s =>
      (List.range s.w.bytes.toNat).foldl (fun m i => m.insert (s.a + i, s.win.isSome) ()) m) m).contains q = true →
      m.contains q = true ∨ ∃ s ∈ l, ∃ i, i < s.w.bytes.toNat ∧ (s.a + i, s.win.isSome) = q := by
    intro l
    induction l with
    | nil => intro m h; exact .inl h
    | cons s l ih =>
      intro m h
      rcases ih _ h with g | ⟨r, h1, h2⟩
      · rcases inner (fun i => (s.a + i, s.win.isSome)) _ _ g with g | ⟨i, h1, h2⟩
        · exact .inl g
        · exact .inr ⟨s, by simp, i, List.mem_range.mp h1, h2⟩
      · exact .inr ⟨r, List.mem_cons_of_mem _ h1, h2⟩
  rcases outer ss {} h with g | g
  · simp at g
  · exact g

theorem applyStores_spec {Mf : Mem} : ∀ l : List (Nat × MemWidth × UInt64), (∀ q ∈ l, ∀ i, i < q.2.1.bytes.toNat → byteOf q.2.2 i = Mf (q.1 + i)) →
    ∀ a, applyStores M l a = Mf a ∨ (applyStores M l a = M a ∧ ∀ q ∈ l, ¬(q.1 ≤ a ∧ a < q.1 + q.2.1.bytes.toNat)) := by
  intro l
  induction l with
  | nil => intro _ a; exact .inr ⟨rfl, fun q hq => by cases hq⟩
  | cons q l ih =>
    intro h a
    obtain ⟨b, w, v⟩ := q
    simp only [applyStores, writeM]
    split
    · rename_i hc
      left
      have := h (b, w, v) (by simp) (a - b) (by dsimp only; omega)
      rw [this]
      congr 1
      dsimp only
      omega
    · rename_i hc
      rcases ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) a with g | ⟨g1, g2⟩
      · exact .inl g
      · refine .inr ⟨g1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hc
        · exact g2 q hq

/-- What `deadOf` lists has no lamports, before and after. -/
theorem deadOf_spec (hX : XOk E X δ) {τ : XSt} : ∀ ts : List Nat, Spec E (deadOf X τ ts) fun l => ∀ u ∈ l, (∀ i, i < 8 → τ.fixed[u * 2 ^ 24 + i]? = some (.k 0)) ∧ readM E.M (u * 2 ^ 24) .b8 = 0 := by
  intro ts
  induction ts with
  | nil => exact Spec.pure fun u hu => by cases hu
  | cons u0 ts ih =>
    unfold deadOf
    refine Spec.bind ih fun l hl => Spec.ite (fun hz => Spec.bind (node_spec _) fun x hx => Spec.bind Spec.table fun tb ok => ?_) fun _ => Spec.pure hl
    by_cases hv : X.facts.value tb x = some 0
    · rw [if_pos hv]
      refine Spec.pure fun u hu => ?_
      rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨fun i hi => by simpa using all_range hz i hi, ?_⟩
        have := Facts.value_sound hX.facts ok hv
        rw [hx] at this
        exact this
      · exact hl u hu
    · rw [if_neg hv]; exact Spec.pure hl

theorem deadOf_mem {τ : XSt} : ∀ ts : List Nat, Spec E (deadOf X τ ts) fun l => ∀ u ∈ l, u ∈ ts := by
  intro ts
  induction ts with
  | nil => exact Spec.pure fun u hu => hu
  | cons u0 ts ih =>
    unfold deadOf
    refine Spec.bind ih fun l hl => Spec.ite (fun _ => Spec.bind Spec.trivial fun x _ => Spec.bind Spec.trivial fun tb _ => Spec.pure ?_) fun _ => Spec.pure fun u hu => List.mem_cons_of_mem _ (hl u hu)
    split
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hl u hu)
    · exact fun u hu => List.mem_cons_of_mem _ (hl u hu)

theorem readM_ext {A B : Mem} {a : Nat} (h : ∀ i, i < 8 → A (a + i) = B (a + i)) : readM A a .b8 = readM B a .b8 :=
  wordIs_eq (readM_is A a .b8) fun i hi => (h i hi).symm

theorem leftOk_data {t : Tab} {dead : List Nat} {cov : Std.HashMap (Nat × Bool) Unit} {a u : Nat} {c : Cell} (hk : X.T.known a = none) (hs : a / 2 ^ 24 = u) (hu : u ≠ 192)
    (h : leftOk X t dead cov a c = true) : wholeCell (noFrame X) t c = .src a ∨ cov.contains (a, false) = true ∨ u ∈ dead := by
  unfold leftOk XEnv.org at h
  rw [hk] at h
  dsimp only at h
  rw [hs, if_neg hu] at h
  simpa only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] using h

theorem leftOk_meta {t : Tab} {dead : List Nat} {cov : Std.HashMap (Nat × Bool) Unit} {a u : Nat} {b : UInt8} {c : Cell} (hk : X.T.known a = some b) (hs : a / 2 ^ 24 = 192) (hu : a % 2 ^ 24 / 40 = u)
    (h : leftOk X t dead cov a c = true) : wholeCell (noFrame X) t c = .k b ∨ u ∈ dead := by
  unfold leftOk XEnv.org at h
  rw [hk] at h
  dsimp only at h
  rw [hs, if_pos rfl, hu] at h
  simpa only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] using h

theorem meta_slot {u j : Nat} (hu : u ≤ 125) (hj : j < 40) : (metaAt u + j) / 2 ^ 24 = 192 ∧ (metaAt u + j) % 2 ^ 24 / 40 = u := by
  have e : metaAt u + j = (40 * u + j) + 2 ^ 24 * 192 := by unfold metaAt; omega
  have h : 40 * u + j < 2 ^ 24 := by omega
  rw [e, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  exact ⟨by omega, by omega⟩

theorem readM_zero {A : Mem} {a : Nat} (h : ∀ i, i < 8 → A (a + i) = 0) : readM A a .b8 = 0 :=
  (wordIs_eq (v := 0) (b := fun _ => 0) (fun i _ => by rw [byteOf_zero]; split <;> rfl) fun i hi => h i hi).symm

/-- The accounts `A` are the accounts `B`, in the shape `T`: the same lamports, and of every account that has
some, the same data; and `B` has its owner and length as they were on `M`. -/
def SameAccts (T : FissionCert.Shape) (M A B : Mem) : Prop :=
  ∀ u, u < T.accts.size → lamOf A u = lamOf B u ∧ (lamOf B u ≠ 0 →
    (∀ j, j < 40 → B (metaAt u + j) = T.start M (metaAt u + j)) ∧ ∀ o, o < (T.acct u).dlen → A (u * 2 ^ 24 + 8 + o) = B (u * 2 ^ 24 + 8 + o))

/-- The return data that `A` and `B` hold is the same. -/
def SameRet (A B : Mem) : Prop := ∀ i, i < 1024 → A (retAt + i) = B (retAt + i)

theorem stores_same (hX : XOk E X δ) (hM : E.M = M) (hT : shapeOk X.T = true) {τ : XSt} {Mf : Mem} (hA : AcctRel E X τ.fixed τ.moved Mf) {ss : List StoreAt} {dead : List Nat} {t : Tab} (ok : Ok E t)
    (hdead : ∀ u ∈ dead, (∀ i, i < 8 → τ.fixed[u * 2 ^ 24 + i]? = some (.k 0)) ∧ readM E.M (u * 2 ^ 24) .b8 = 0)
    (hin : ∀ u ∈ dead, u < X.T.accts.size) (hm : ∀ s ∈ ss, Matches E X Mf τ s) (hall : allStored X t dead ss τ = true) :
    SameAccts X.T M (applyStores M (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse) Mf ∧
      SameRet (applyStores M (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse) Mf := by
  unfold allStored at hall
  rw [Bool.and_eq_true, Bool.and_eq_true, Std.HashMap.all_eq_true_iff_forall_mem_getElem, Std.HashMap.all_eq_true_iff_forall_mem_getElem] at hall
  obtain ⟨⟨c1, c2⟩, -⟩ := hall
  change ∀ a (h : a ∈ τ.fixed), leftOk X t dead (coverOf ss) a τ.fixed[a] = true at c1
  change ∀ a (h : a ∈ τ.moved), decide (wholeCell (noFrame X) t τ.moved[a].2 = .srcx a τ.moved[a].1 ∨ (coverOf ss).contains (a, true) = true) = true at c2
  have left : ∀ a c, τ.fixed[a]? = some c → leftOk X t dead (coverOf ss) a c = true := fun a c h => by
    obtain ⟨hin, e⟩ := Std.HashMap.getElem?_eq_some_iff.mp h
    rw [← e]; exact c1 a hin
  -- a byte that the shape says nothing of, and that is no byte of a dead account
  have at_a : ∀ a, X.T.known a = none → (∀ c, τ.fixed[a]? = some c → wholeCell (noFrame X) t c = .src a ∨ (coverOf ss).contains (a, false) = true) →
      applyStores M (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse a = Mf a := fun a hk hf => by
    have h1 := applyStores_spec (M := M) (Mf := Mf) (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse (fun q hq i hi => by
      simp only [List.mem_reverse, List.mem_map] at hq
      obtain ⟨s, hs, rfl⟩ := hq
      exact (hm s hs i hi).1) a
    rcases h1 with g | ⟨g1, g2⟩
    · exact g
    · rw [g1]
      have none_at : ∀ s ∈ ss, ∀ i, i < s.w.bytes.toNat → a ≠ s.addr E X + i := fun s hs i hi e => by
        refine g2 (s.addr E X, s.w, s.x.val E) (by simp only [List.mem_reverse, List.mem_map]; exact ⟨s, hs, rfl⟩) ?_
        dsimp only
        omega
      rcases hA.rest a with g | ⟨c, g⟩ | ⟨b, v, c, g, ga⟩
      · rw [g, FissionCert.Shape.start, hk, hM]; rfl
      · rcases hf c g with q | q
        · have := wholeCell_is (F := noFrame X) hX.wins ok (hA.fix a c g).1
          rw [q] at this
          simp only [Cell.Is] at this
          rw [this, hM]
        · obtain ⟨s, hs, i, hi, e2⟩ := coverOf_mem q
          have hn : s.win = none := by simpa using congrArg Prod.snd e2
          refine absurd ?_ (none_at s hs i hi)
          have : a = s.a + i := (congrArg Prod.fst e2).symm
          simp only [StoreAt.addr, hn]
          exact this
      · obtain ⟨hin, e⟩ := Std.HashMap.getElem?_eq_some_iff.mp g
        rcases of_decide_eq_true (c2 b hin) with q | q
        · have := wholeCell_is (F := noFrame X) hX.wins ok (hA.mov b v c g).1
          rw [e] at q
          dsimp only at q
          rw [q] at this
          simp only [Cell.Is, noFrame] at this
          rw [ga, this, hM]
        · obtain ⟨s, hs, i, hi, e2⟩ := coverOf_mem q
          have hb : s.a + i = b := congrArg Prod.fst e2
          cases hw : s.win with
          | none => rw [hw] at e2; simp at e2
          | some w =>
            obtain ⟨p1, p2, p3⟩ := (hm s hs i hi).2 w hw
            rw [hb] at p1 p2 p3
            refine absurd ?_ (none_at s hs i hi)
            rw [ga, p3 v c g, p1.rep_at hX, p2]
  unfold shapeOk at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨hn, hd⟩ := hT
  refine ⟨?_, fun i hi => ?_⟩
  case refine_2 =>
    have e1 : (retAt + i) / 2 ^ 24 = 127 := by unfold retAt; omega
    have hk : X.T.known (retAt + i) = none := by
      unfold FissionCert.Shape.known
      simp only [e1]
      rw [if_neg (by omega), if_neg (by omega)]
    refine at_a _ hk fun c hc => ?_
    rcases leftOk_data hk e1 (by omega) (left _ _ hc) with q | q | q
    · exact .inl q
    · exact .inr q
    · exact absurd (hin _ q) (by omega)
  intro u hu
  have hdl : (X.T.acct u).dlen + 8 ≤ 2 ^ 24 := by
    have := Array.all_eq_true.mp hd u hu
    have e : X.T.acct u = X.T.accts[u] := by unfold FissionCert.Shape.acct; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu]; rfl
    rw [e]; simpa using this
  have known : ∀ o, o < 8 + (X.T.acct u).dlen → X.T.known (u * 2 ^ 24 + o) = none ∧ (u * 2 ^ 24 + o) / 2 ^ 24 = u := fun o ho => by
    have e1 : (u * 2 ^ 24 + o) / 2 ^ 24 = u := by omega
    have e2 : (u * 2 ^ 24 + o) % 2 ^ 24 = o := by omega
    refine ⟨?_, e1⟩
    unfold FissionCert.Shape.known
    simp only [e1, e2]
    rw [if_neg (by omega), if_neg (by omega)]
  by_cases hdu : u ∈ dead
  · obtain ⟨h1, h2⟩ := hdead u hdu
    have zf : ∀ i, i < 8 → Mf (u * 2 ^ 24 + i) = 0 := fun i hi => (hA.fix _ _ (h1 i hi)).1
    have zm : ∀ i, i < 8 → M (u * 2 ^ 24 + i) = 0 := fun i hi => by
      have := readM_is E.M (u * 2 ^ 24) .b8 i hi
      rw [h2, byteOf_zero] at this
      rw [← hM]
      exact (this.trans (if_pos (show i < 8 from hi))).symm
    have hlf : lamOf Mf u = 0 := readM_zero zf
    refine ⟨readM_ext fun i hi => ?_, fun hne => absurd hlf hne⟩
    have h1 := applyStores_spec (M := M) (Mf := Mf) (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse (fun q hq i hi => by
      simp only [List.mem_reverse, List.mem_map] at hq
      obtain ⟨s, hs, rfl⟩ := hq
      exact (hm s hs i hi).1) (u * 2 ^ 24 + i)
    rcases h1 with g | ⟨g, -⟩
    · exact g
    · rw [g, zm i hi, zf i hi]
  · have fine : ∀ o, o < 8 + (X.T.acct u).dlen → applyStores M (ss.map fun q => (q.addr E X, q.w, q.x.val E)).reverse (u * 2 ^ 24 + o) = Mf (u * 2 ^ 24 + o) := fun o ho => by
      obtain ⟨k1, k2⟩ := known o ho
      refine at_a _ k1 fun c hc => ?_
      rcases leftOk_data k1 k2 (by omega) (left _ _ hc) with q | q | q
      · exact .inl q
      · exact .inr q
      · exact absurd q hdu
    refine ⟨readM_ext fun i hi => fine i (by omega), fun _ => ⟨fun j hj => ?_, fun o ho => ?_⟩⟩
    · obtain ⟨e1, e2⟩ := meta_slot (u := u) (j := j) (by omega) hj
      have hks : ∃ b, X.T.known (metaAt u + j) = some b := by unfold FissionCert.Shape.known; simp only [e1, if_true]; exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hks
      have hst : X.T.start M (metaAt u + j) = b := by rw [FissionCert.Shape.start, hb]; rfl
      rw [hst]
      rcases hA.rest (metaAt u + j) with g | ⟨c, g⟩ | ⟨b', v, c, g, ga⟩
      · rw [g, FissionCert.Shape.start, hb]; rfl
      · rcases leftOk_meta hb e1 e2 (left _ _ g) with q | q
        · have h1 := wholeCell_is (F := noFrame X) hX.wins ok (hA.fix _ _ g).1
          rw [q] at h1
          exact h1
        · exact absurd q hdu
      · obtain ⟨-, -, w, hw, rfl, -, hfx⟩ := hA.mov b' v c g
        have hz := hw.at hX
        rw [hw.rep_at hX] at ga
        have := hX.org w (metaAt u + j) hw.1 hfx (by omega) (by omega)
        rw [hb] at this
        cases this
    · have := fine (8 + o) (by omega)
      rwa [← Nat.add_assoc] at this

end

/-! ## The theorem -/

/-- What a kept path promises: on the reference machine the transaction's instructions run to their ends and
leave the accounts of `M'`; or one of them returns the error `code`, and nothing changes. `u` is what the
transaction has then used of its limit. -/
def Promise (base : Handlers) (Ps : Array Prog) (fuel : Nat) (c : Cert) (M M' : Mem) (u : UInt64) : Prop :=
  (c.code = 0 ∧ ∃ Mf, runIxs c.shape M Ps base fuel 0 c.shape.ixs.toList (c.shape.start M) c.limit = some (.done Mf (c.limit - u.toNat)) ∧ SameAccts c.shape M M' Mf) ∨
    ((∃ k, runIxs c.shape M Ps base fuel 0 c.shape.ixs.toList (c.shape.start M) c.limit = some (.failed k c.code (c.limit - u.toNat))) ∧ M' = M ∧ c.code ≠ 0)

/-- `Promise`, and that the bytes at `retAt` are the programs' too: what the last instruction returned, when the shape wants it
(`Shape.keep`). -/
def PromiseRet (base : Handlers) (Ps : Array Prog) (fuel : Nat) (c : Cert) (M M' : Mem) (u : UInt64) : Prop :=
  (c.code = 0 ∧ ∃ Mf, runIxs c.shape M Ps base fuel 0 c.shape.ixs.toList (c.shape.start M) c.limit = some (.done Mf (c.limit - u.toNat)) ∧ SameAccts c.shape M M' Mf ∧ SameRet M' Mf) ∨
    ((∃ k, runIxs c.shape M Ps base fuel 0 c.shape.ixs.toList (c.shape.start M) c.limit = some (.failed k c.code (c.limit - u.toNat))) ∧ M' = M ∧ c.code ≠ 0)

theorem PromiseRet.promise {base : Handlers} {Ps : Array Prog} {fuel : Nat} {c : Cert} {M M' : Mem} {u : UInt64} (h : PromiseRet base Ps fuel c M M' u) : Promise base Ps fuel c M M' u :=
  h.imp (fun ⟨h0, Mf, h1, h2, _⟩ => ⟨h0, Mf, h1, h2⟩) id

/-- The windows see nothing that the shape knows. -/
theorem winsKnown_ok {T : FissionCert.Shape} {ws : Array Win} (h : winsKnown T ws = true) {w a : Nat} (hw : w < ws.size) (hf : ws[w]!.fixedAt = false) (h1 : ws[w]!.zlo ≤ a) (h2 : a < ws[w]!.zhi) :
    T.known a = none := by
  have := Array.all_eq_true.mp h w hw
  rw [← getElem!_pos ws w hw, hf, Bool.false_or] at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, slotOf, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at this
  obtain ⟨⟨e1, e2⟩, e3⟩ := this
  have e1 := of_decide_eq_true e1
  have e2 := of_decide_eq_true e2
  have e3 := e3.imp of_decide_eq_true of_decide_eq_true
  unfold FissionCert.Shape.known
  dsimp only
  rw [if_neg (by omega), if_neg]
  intro g
  have e : a / 2 ^ 24 = ws[w]!.zlo / 2 ^ 24 := by omega
  rw [e] at g
  omega

/-- What the check of a tape goes by: the tape's values in the table, and an environment that holds. -/
structure EnvOk (E : World) (Ps : Array Prog) (c : Cert) (r : Array Atom × XEnv) : Prop where
  form : tapeOk c.tape = true
  shape : shapeOk c.shape = true
  size : r.1.size = c.tape.consts.size + c.tape.ops.size
  vals : Canon E r.1
  env : ∃ δ, XOk E r.2 δ
  calls : CallsOk E r.2
  progs : r.2.Ps = Ps
  accts : r.2.T = c.shape

theorem refs_lt {t : FissionTape} (hform : tapeOk t = true) : ∀ i, (hi : i < t.ops.toList.length) → ∀ a ∈ t.ops.toList[i].refs, a < t.consts.size + i := fun i hi a ha => by
  have hi' : i < t.ops.size := by simpa using hi
  refine refs_of hform hi' ?_
  rw [getElem!_pos t.ops i hi']
  simpa using ha

/-- The world in which a tape's run `fin` on `M` is judged. -/
theorem envTM_spec {E : World} {Ps : Array Prog} {c : Cert} {M : Mem} {fin : TSt} (eP : E.Ps = Ps) (eT : E.T = fin.vals) (eM : E.M = M)
    (hrun : trun Ps c.tape M c.tape.ops.toList { vals := c.tape.consts } = some fin) : Spec E (envTM Ps c) (EnvOk E Ps c) := by
  unfold envTM
  refine Spec.guard fun hform => Spec.guard fun hshape => ?_
  have hsz : fin.vals.size = c.tape.consts.size + c.tape.ops.size := by simpa using (trun_vals _ _ _ hrun).1
  have hlen : c.tape.ops.toList.length = c.tape.ops.size := by simp
  have hrefs : ∀ i, (hi : i < c.tape.ops.toList.length) → ∀ a ∈ c.tape.ops.toList[i].refs, a < c.tape.consts.size + i := fun i hi a ha => by
    have hi' : i < c.tape.ops.size := by simpa using hi
    refine refs_of hform hi' ?_
    rw [getElem!_pos c.tape.ops i hi']
    simpa using ha
  refine Spec.bind (canon_spec eP eM hform hrun eT c.tape.ops.toList 0 _ rfl (Nat.zero_le _) (by simp) fun k hk => ?_) fun vals hvals => ?_
  · have hk' : k < c.tape.consts.size := by simpa using hk
    rw [eT, (trun_vals _ _ _ hrun).2 k hk']
    simp [opnd, Array.getD_eq_getD_getElem?, hk', Atom.val]
  obtain ⟨vn, vc⟩ := hvals
  refine Spec.bind Spec.table fun tab ok => ?_
  obtain ⟨gheld, rheld⟩ := held hrun hform
  have facts : FactsOk E (factsOf tab vals c.tape.ops.toList {}) := factsOf_ok ok _ _ ⟨fun n b h => by simp at h, fun n b h => by simp at h⟩ fun a pol ha => by
    obtain ⟨g1, g2⟩ := gheld a pol ha
    rw [vc a (by omega), eT]
    exact g1
  dsimp only
  split
  · rename_i ws hws
    have hw : ∀ i, i < ws.toArray.size → WinOk E ws.toArray[i]! (deltaOf E ws.toArray[i]!) := fun i hi => by
      obtain ⟨h, -, hh⟩ := mapM_mem hws ws.toArray[i]! (by simpa using getElem!_mem' hi)
      refine winOf_ok ok (fun a b c hm => ?_) hh
      obtain ⟨g1, g2, g3, g4⟩ := rheld a b c hm
      rw [vc a (by omega), vc b (by omega), vc c (by omega), eT]
      exact g1
    refine Spec.bind (repsOf_spec facts (fun i hi => (hw i hi).d) _ _ (fun q hq => ?_) ⟨by simp, fun i hi => ?_⟩) fun reps hreps => ?_
    · obtain ⟨i, j⟩ := q
      have := mem_pairs.mp hq
      simp only [List.size_toArray]
      omega
    · have : (List.range ws.length).getD i 0 = i := by
        have : i < ws.length := by simpa using hi
        simp [List.getD_eq_getElem?_getD, this]
      rw [this]
      exact ⟨hi, rfl⟩
    have hw' : ∀ i, i < (withReps ws.toArray reps).size → WinOk E (withReps ws.toArray reps)[i]! (deltaOf E ws.toArray[i]!) := fun i hi => by
      rw [withReps_size] at hi
      rw [withReps_get hi]
      have := hw i hi
      exact ⟨this.d, this.disp, this.lt, this.low, this.high, this.zlo, this.zhi, this.slo, this.shi⟩
    refine Spec.bind (allApart_spec facts (δ := fun i => deltaOf E ws.toArray[i]!) hw' _ fun q hq => ?_) fun _ hap => ?_
    · obtain ⟨i, j⟩ := q
      have := mem_pairs.mp hq
      dsimp only
      omega
    have hW := winsOk hw hreps hap
    refine Spec.guard fun hknown => ?_
    generalize hXd : ({ Ps := Ps, facts := factsOf tab vals c.tape.ops.toList {}, wins := withReps ws.toArray reps, calls := (callsOf c.tape vals).toArray, T := c.shape, tapeNodes := tab.nodes.size } : XEnv) = X
    have hX : XOk E X fun i => deltaOf E ws.toArray[i]! := by rw [← hXd]; exact ⟨facts, hW, fun w a h1 h2 h3 h4 => winsKnown_ok hknown h1 h2 h3 h4, derivesOk eP eM hform hrun eT vn vc rfl⟩
    have hC : CallsOk E X := callsOk eP eM hform hrun eT vn vc (by rw [← hXd]) (by rw [← hXd])
    have hXP : X.Ps = Ps := by rw [← hXd]
    have hXT : X.T = c.shape := by rw [← hXd]
    exact Spec.pure ⟨hform, hshape, vn, vc, ⟨_, hX⟩, hC, hXP, hXT⟩
  · exact Spec.fail

/-- What the check of a tape says for every budget `L`: the units are within the certificate's limit, and a run that has
as many as the tape takes does what the tape does. -/
theorem certifyFissionTape_both {Ps : Array Prog} {c : Cert} (hc : certifyFissionTape Ps c = true) {base : Handlers} {M M' : Mem} {u : UInt64}
    (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) (hD : Distinct c.shape M) (ht : evalTape Ps c.tape M = some (M', u)) {L fuel : Nat} (hL : L < 2 ^ 40) (hfuel : L ≤ fuel) :
    (u.toNat ≤ c.limit ∧ c.limit < 2 ^ 40) ∧ (u.toNat ≤ L → PromiseRet base Ps fuel { c with limit := L } M M' u) := by
  unfold evalTape at ht
  rw [Option.map_eq_some_iff] at ht
  obtain ⟨fin, hrun, he⟩ := ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  unfold certifyFissionTape certify? at hc
  cases hr : (certifyTM Ps c).run {} with
  | error e => rw [hr] at hc; cases hc
  | ok r =>
    obtain ⟨un, T⟩ := r
    rw [hr] at hc
    dsimp only at hc
    have hwf : T.wf = true := by
      cases h : T.wf with
      | true => rfl
      | false => rw [h] at hc; cases hc
    have okT := exists_world hwf Ps fin.vals M
    generalize hE : ({ Ps := Ps, T := fin.vals, M := M, V := nodeV Ps fin.vals M T, M1 := M } : World) = E at okT
    have eP : E.Ps = Ps := by rw [← hE]
    have eT : E.T = fin.vals := by rw [← hE]
    have eM : E.M = M := by rw [← hE]
    refine (?_ : Spec E (certifyTM Ps c) fun _ => _) {} un T hr okT
    clear hr hwf okT hc hE un T
    unfold certifyTM
    refine Spec.bind (envTM_spec eP eT eM hrun) fun q hq => ?_
    obtain ⟨vals, X⟩ := q
    obtain ⟨hform, hshape, vn, vc, ⟨δ, hX⟩, hC, hXP, hXT⟩ := hq
    dsimp only at vn vc hX hC hXP hXT ⊢
    have hsz : fin.vals.size = c.tape.consts.size + c.tape.ops.size := by simpa using (trun_vals _ _ _ hrun).1
    have hlen : c.tape.ops.toList.length = c.tape.ops.size := by simp
    have hrefs := refs_lt hform
    obtain ⟨gheld, -⟩ := held hrun hform
    refine Spec.bind (runAll_spec (c0 := L) (n := fuel) hX hC (by rw [eP, hXP]) (by rw [hXT, eM]; exact hD) (by omega) (base := base) (by rw [hXP, hXT, eM]; exact hS) (by omega) c.code _ 0 _ (fun j => by rw [hXT]; simp)) fun r hr => ?_
    obtain ⟨okb, τ⟩ := r
    obtain ⟨-, hr⟩ := hr
    dsimp only at hr ⊢
    refine Spec.guard fun hcode => Spec.bind Spec.table fun t1 ok1 => ?_
    split
    · rename_i un hun
      obtain ⟨u1, u2⟩ := units_spec _ _ _ _ hrun hrefs (fun a ha => by cases ha) hun
      refine Spec.guard fun hu => ?_
      have hu := unitsOk_sound ok1 hrun eT (fun g hg => ?_) hu
      · obtain ⟨b1, b2, b3, b4⟩ := hu
        have uval : (opnd vals un).val E = fin.units := by rw [vc un (by omega), eT, u1]
        rw [uval] at b4
        by_cases hLu : fin.units.toNat ≤ L
        case neg => exact Spec.trivial.mono fun _ _ => ⟨⟨by omega, b2⟩, fun h => absurd h hLu⟩
        have hends := hr (by omega) (X.T.start E.M) ⟨fun a c h => by simp at h, fun a v c h => by simp at h, fun a => .inl rfl⟩
        have hcu : (L : Int) - charge E τ = L - fin.units.toNat := by omega
        rw [show ((L : Int) - (charge E { pc := 0, regs := #[], stk0 := 0 } : Nat)) = L by simp [charge], hcu, hXT, hXP, eM] at hends
        refine Spec.bind (Spec.except fun ss hss => hss) fun ss hss => ?_
        obtain ⟨st1, st2⟩ := stores_spec hX.wins (fun k hk => by rw [vc k hk, eT]) _ _ _ hrun (by simp; omega) hrefs hss
        simp only [List.append_nil] at st1
        unfold finish PromiseRet
        rcases hends with ⟨d1, Mf, d2, d3⟩ | ⟨d1, d4, k, d2⟩
        · replace d1 : okb = true := d1
          rw [if_pos d1]
          refine Spec.bind (storesMatch_spec hX d3 ss st2) fun _ hm => Spec.bind (P := fun l => (∀ u ∈ l, (∀ i, i < 8 → τ.fixed[u * 2 ^ 24 + i]? = some (.k 0)) ∧ readM E.M (u * 2 ^ 24) .b8 = 0) ∧ ∀ u ∈ l, u < X.T.accts.size)
              (fun t a t' e ok => ⟨deadOf_spec hX _ t a t' e ok, fun u hu => List.mem_range.mp (deadOf_mem _ t a t' e ok u hu)⟩) fun dead hdead => Spec.bind Spec.table fun t2 ok2 => Spec.ensure fun hall => ⟨⟨by omega, b2⟩, fun _ => .inl ⟨of_decide_eq_true (hcode.symm.trans d1), Mf, d2, ?_⟩⟩
          rw [st1, ← hXT]
          exact stores_same hX eM (by rw [hXT]; exact hshape) d3 ok2 hdead.1 hdead.2 hm hall
        · replace d1 : okb = false := d1
          rw [if_neg (by rw [d1]; decide)]
          refine Spec.ensure fun hemp => ⟨⟨by omega, b2⟩, fun _ => .inr ⟨⟨k, d2⟩, ?_, d4⟩⟩
          rw [st1, List.isEmpty_iff.mp hemp]
          rfl
      · unfold trueGuards at hg
        rw [List.mem_filterMap] at hg
        obtain ⟨o, ho, hg⟩ := hg
        split at hg
        · rename_i a
          cases hg
          obtain ⟨g1, g2⟩ := gheld a true ho
          rw [vc a (by omega), eT]
          simpa using g1
        · cases hg
    · exact Spec.fail

/-- **A certified tape does what the transaction does, with any budget that is enough for it.** The limit of the
certificate does not matter: a transaction with `L` compute units runs as the tape says whenever the units the tape gives are
at most `L`. -/
theorem certifyFissionTape_budget {Ps : Array Prog} {c : Cert} (hc : certifyFissionTape Ps c = true) {base : Handlers} {M M' : Mem} {u : UInt64}
    (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) (hD : Distinct c.shape M) (ht : evalTape Ps c.tape M = some (M', u)) {L fuel : Nat} (hu : u.toNat ≤ L) (hL : L < 2 ^ 40) (hfuel : L ≤ fuel) :
    Promise base Ps fuel { c with limit := L } M M' u := ((certifyFissionTape_both hc hS hD ht hL hfuel).2 hu).promise

/-- **A certified tape does what the transaction does.** On every state of the accounts where its guards hold,
with system calls that keep their contracts (`BaseOk`) and accounts of different addresses, the transaction of
the certificate's shape runs on the reference machine, with every program its programs call, to the accounts and
the units the tape gives, or fails as recorded. -/
theorem certifyFissionTape_sound {Ps : Array Prog} {c : Cert} (hc : certifyFissionTape Ps c = true) {base : Handlers} {M M' : Mem} {u : UInt64}
    (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) (hD : Distinct c.shape M) (ht : evalTape Ps c.tape M = some (M', u)) {fuel : Nat} (hfuel : c.limit ≤ fuel) :
    u.toNat ≤ c.limit ∧ Promise base Ps fuel c M M' u := by
  obtain ⟨⟨h1, h2⟩, -⟩ := certifyFissionTape_both (L := 0) (fuel := 0) hc hS hD ht (by decide) (Nat.le_refl _)
  exact ⟨h1, certifyFissionTape_budget hc hS hD ht h1 h2 hfuel⟩

/-- **Two paths that hold on one state agree.** Certified paths of one shape and limit take the same units; both end,
with the same accounts, or both fail. So it does not matter which of a structure's paths is tried first. -/
theorem certified_agree {Ps : Array Prog} {a b : Cert} (ha : certifyFissionTape Ps a = true) (hb : certifyFissionTape Ps b = true) (hs : a.shape = b.shape) (hl : a.limit = b.limit)
    {base : Handlers} {M A B : Mem} {u v : UInt64} (hS : ∀ P ∈ Ps, ∀ n, BaseOk a.shape M P (base P n)) (hD : Distinct a.shape M)
    (ea : evalTape Ps a.tape M = some (A, u)) (eb : evalTape Ps b.tape M = some (B, v)) :
    u = v ∧ ((A = M ∧ B = M ∧ a.code = b.code) ∨ ∃ Mf, SameAccts a.shape M A Mf ∧ SameAccts a.shape M B Mf) := by
  obtain ⟨a1, a2⟩ := certifyFissionTape_sound ha hS hD ea (Nat.le_refl _)
  obtain ⟨b1, b2⟩ := certifyFissionTape_sound hb (by rw [← hs]; exact hS) (by rw [← hs]; exact hD) eb (Nat.le_refl _)
  unfold Promise at a2 b2
  rw [← hs, ← hl] at b2
  rw [← hl] at b1
  have units : ∀ {x y : UInt64}, ((a.limit : Int) - x.toNat = a.limit - y.toNat) → x = y := fun h => UInt64.toNat.inj (by omega)
  rcases a2 with ⟨-, Ma, r1, s1⟩ | ⟨⟨k, r1⟩, c1, -⟩ <;> rcases b2 with ⟨-, Mb, r2, s2⟩ | ⟨⟨k', r2⟩, c2, -⟩ <;> rw [r1] at r2 <;> injection r2 with r2
  · injection r2 with e1 e2
    subst e1
    exact ⟨units e2, .inr ⟨Ma, s1, s2⟩⟩
  · cases r2
  · cases r2
  · injection r2 with e0 e1 e2
    exact ⟨units e2, .inl ⟨c1, c2, e1⟩⟩

/-! ## The limit a transaction has -/

theorem certifyFissionTape_form {Ps : Array Prog} {c : Cert} (hc : certifyFissionTape Ps c = true) : tapeOk c.tape = true := by
  by_cases h : tapeOk c.tape = true
  · exact h
  · exfalso
    have e : (certifyTM Ps c).run {} = .error "form" := by
      unfold certifyTM envTM ensure
      rw [if_neg h]
      rfl
    unfold certifyFissionTape certify? at hc
    rw [e] at hc
    cases hc

theorem limitGuarded_sound {Ps : Array Prog} {t : FissionTape} {M M' : Mem} {u : UInt64} (hok : tapeOk t = true) (hg : limitGuarded t = true) (ht : evalTape Ps t M = some (M', u)) :
    u ≤ readM M limitAt .b8 := by
  unfold evalTape at ht
  rw [Option.map_eq_some_iff] at ht
  obtain ⟨fin, hrun, he⟩ := ht
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  unfold limitGuarded at hg
  split at hg
  · cases hg
  · rename_i un hun
    obtain ⟨u1, -⟩ := units_spec _ _ _ _ hrun (refs_lt hok) (fun a ha => by cases ha) hun
    rw [List.any_eq_true] at hg
    obtain ⟨o, ho, hg⟩ := hg
    split at hg
    · rename_i a
      obtain ⟨g1, g2⟩ := (held hrun hok).1 a true ho
      rw [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨h1, hg⟩ := hg
      split at hg
      · rename_i x y hop
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨⟨rfl, h2⟩, h3⟩ := hg
        have hi : a - t.consts.size < t.ops.size := by omega
        have hx := refs_of hok hi (a := x) (by rw [hop]; simp [FissionOp.refs])
        have hy := refs_of hok hi (a := y) (by rw [hop]; simp [FissionOp.refs])
        obtain ⟨s, s', b1, b2, b3⟩ := before hrun hi
        rw [hop] at b3
        cases b3
        have v1 := defined b2 b1 rfl
        obtain ⟨q, q', d1, d2, d3⟩ := before hrun (i := y - t.consts.size) (by omega)
        rw [h3] at d3
        cases d3
        have v2 := defined d2 d1 rfl
        rw [show t.consts.size + (a - t.consts.size) = a by omega, b1.v hx, b1.v hy] at v1
        rw [show t.consts.size + (y - t.consts.size) = y by omega] at v2
        rw [v1, v2, ← u1] at g1
        by_cases g : fin.units ≤ readM M limitAt .b8
        · exact g
        · simp [BinOp.eval, bit, g] at g1
      · cases hg
    · cases hg

/-- **What a 1 of `trjitt_certify_fission_tape` means**: the words are a certificate whose tape does
what the transaction does with the programs `Ps`, each of them loaded from its ELF file (`progOf`), and with whatever
limit of compute units lies in its memory: where the limit is too low, the tape does not hold. -/
theorem certifyWords_sound {Ps : Array Prog} {w : ByteArray} (h : certifyWords Ps w = 1) :
    ∃ c, parse w = .ok c ∧
      ∀ (base : Handlers) (M M' : Mem) (u : UInt64), (∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) → Distinct c.shape M → evalTape Ps c.tape M = some (M', u) →
        ∀ L fuel, (readM M limitAt .b8).toNat = L → L < 2 ^ 40 → L ≤ fuel → u.toNat ≤ L ∧ Promise base Ps fuel { c with limit := L } M M' u := by
  unfold certifyWords at h
  split at h
  · rename_i c h2
    split at h
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      refine ⟨c, h2, fun base M M' u hS hD ht L fuel hL hL' hf => ?_⟩
      have hform : tapeOk c.tape = true := certifyFissionTape_form hc.1
      have hle : u.toNat ≤ L := by rw [← hL]; exact UInt64.le_iff_toNat_le.mp (limitGuarded_sound hform hc.2 ht)
      exact ⟨hle, certifyFissionTape_budget hc.1 hS hD ht hle hL' hf⟩
    · cases h
  · cases h

end Trjitt.Decompile.FissionCert
