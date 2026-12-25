import Trjitt.Decompile.FissionTapeRun
import Trjitt.Decompile.FissionTapeCheck

/-!
# What the parts of the check establish

For a tape that runs on a state of the accounts: values for the checker's nodes, the facts its guards
give, its calls, its windows and its compute units. `FissionTapeSound.lean` puts them together.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData setRgn)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Values for the nodes -/

/-- The value of node `i`, from those of the nodes before it. -/
def nodeV (Ps : Array Prog) (T : Array UInt64) (M : Mem) (t : Tab) (i : Nat) : UInt64 :=
  match t.nodes[i]? with
  | none => 0
  | some n => n.val { Ps := Ps, T := T, M := M, V := fun a => if _h : a < i then nodeV Ps T M t a else 0, M1 := M }
termination_by i

theorem val_congr {E E' : World} {x : Atom} (h : ∀ n, x = .v n → E.V n = E'.V n) : x.val E = x.val E' := by
  cases x with
  | k c => rfl
  | v n => exact h n rfl

theorem node_congr {E E' : World} {n : Node} (h1 : E.Ps = E'.Ps) (h2 : E.T = E'.T) (h3 : E.M = E'.M)
    (h : ∀ m, .v m ∈ n.refs → E.V m = E'.V m) : n.val E = n.val E' := by
  have v : ∀ x ∈ n.refs, x.val E = x.val E' := fun x hx => val_congr fun m e => h m (e ▸ hx)
  cases n with
  | raw i => simp only [Node.val, h2]
  | load w a => simp only [Node.val, h3]
  | loadx w a d => simp only [Node.val, h3, v d (by simp [Node.refs])]
  | un op a => simp only [Node.val, v a (by simp [Node.refs])]
  | bin op a b => simp only [Node.val, v a (by simp [Node.refs]), v b (by simp [Node.refs])]
  | ro p w a => simp only [Node.val, h1, v a (by simp [Node.refs])]

/-- A table whose nodes are made of earlier ones has values. -/
theorem exists_world {t : Tab} (h : t.wf = true) (Ps : Array Prog) (T : Array UInt64) (M : Mem) :
    Ok { Ps := Ps, T := T, M := M, V := nodeV Ps T M t, M1 := M } t := by
  intro i n hn
  have hi := (Array.getElem?_eq_some_iff.mp hn).1
  unfold Tab.wf at h
  rw [List.all_eq_true] at h
  have hw := h i (List.mem_range.mpr hi)
  rw [getElem!_pos t.nodes i hi, (Array.getElem?_eq_some_iff.mp hn).2, List.all_eq_true] at hw
  show nodeV Ps T M t i = _
  rw [nodeV, hn]
  refine node_congr rfl rfl rfl fun m hm => ?_
  have := hw _ hm
  simp only [decide_eq_true_eq] at this
  simp only [this, dite_true]

/-! ## The tape's run, operation by operation -/

section
variable {Ps : Array Prog} {t : FissionTape} {M : Mem}

theorem trun_append (a b : List FissionOp) (s : TSt) : trun Ps t M (a ++ b) s = (trun Ps t M a s).bind (trun Ps t M b) := by
  induction a generalizing s with
  | nil => rfl
  | cons o a ih =>
    simp only [List.cons_append, trun]
    cases tstep Ps t M s o with
    | none => rfl
    | some s' => exact ih s'

/-- What an operation defines, and what it asks. -/
theorem tstep_vals {s s' : TSt} {o : FissionOp} (h : tstep Ps t M s o = some s') : ∃ x, s'.vals = s.vals.push x := by
  cases o <;> simp only [tstep, Option.some.injEq] at h <;>
    first
    | (subst h; exact ⟨_, rfl⟩)
    | skip
  · repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)
  · split at h <;> cases h; exact ⟨_, rfl⟩
  · repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)
  · split at h <;> cases h; exact ⟨_, rfl⟩

theorem trun_vals : ∀ (l : List FissionOp) (s s' : TSt), trun Ps t M l s = some s' →
    s'.vals.size = s.vals.size + l.length ∧ ∀ k, k < s.vals.size → s'.vals.getD k 0 = s.vals.getD k 0 := by
  intro l
  induction l with
  | nil => intro s s' h; cases h; exact ⟨rfl, fun _ _ => rfl⟩
  | cons o l ih =>
    intro s s' h
    simp only [trun, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨x, hx⟩ := tstep_vals h1
    obtain ⟨g1, g2⟩ := ih _ _ h2
    refine ⟨by rw [g1, hx]; simp; omega, fun k hk => ?_⟩
    rw [g2 k (by rw [hx]; simp; omega), hx]
    simp only [Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]

/-- The state before operation `i`. -/
structure Before (Ps : Array Prog) (t : FissionTape) (M : Mem) (T : Array UInt64) (i : Nat) (s : TSt) : Prop where
  size : s.vals.size = t.consts.size + i
  vals : ∀ k, k < s.vals.size → s.vals.getD k 0 = T.getD k 0
  run : trun Ps t M (t.ops.toList.take i) { vals := t.consts } = some s

theorem before {fin : TSt} (h : trun Ps t M t.ops.toList { vals := t.consts } = some fin) {i : Nat} (hi : i < t.ops.size) :
    ∃ s s', Before Ps t M fin.vals i s ∧ Before Ps t M fin.vals (i + 1) s' ∧ tstep Ps t M s t.ops[i]! = some s' := by
  have cut : ∀ j, j ≤ t.ops.size → ∃ s, Before Ps t M fin.vals j s := fun j hj => by
    rw [← List.take_append_drop j t.ops.toList, trun_append, Option.bind_eq_some_iff] at h
    obtain ⟨s, h1, h2⟩ := h
    obtain ⟨g1, -⟩ := trun_vals _ _ _ h1
    obtain ⟨-, g2⟩ := trun_vals _ _ _ h2
    exact ⟨s, by rw [g1]; simp; omega, fun k hk => (g2 k hk).symm, h1⟩
  obtain ⟨s, hs⟩ := cut i (by omega)
  obtain ⟨s', hs'⟩ := cut (i + 1) hi
  refine ⟨s, s', hs, hs', ?_⟩
  have := hs'.run
  have hi' : i < t.ops.toList.length := by simpa using hi
  rw [List.take_succ_eq_append_getElem hi', trun_append, hs.run] at this
  simp only [Option.bind_some, trun, Option.bind_eq_some_iff] at this
  obtain ⟨s2, h1, h2⟩ := this
  cases h2
  rw [getElem!_pos t.ops i hi]
  simpa using h1

theorem Before.v {T : Array UInt64} {i : Nat} {s : TSt} (h : Before Ps t M T i s) {a : Nat} (ha : a < t.consts.size + i) : s.v a = T.getD a 0 :=
  h.vals a (by rw [h.size]; exact ha)

/-- The value operation `i` defined. -/
theorem defined {T : Array UInt64} {i : Nat} {s s' : TSt} {x : UInt64} (h' : Before Ps t M T (i + 1) s') (h : Before Ps t M T i s)
    (hx : s'.vals = s.vals.push x) : T.getD (t.consts.size + i) 0 = x := by
  rw [← h'.vals _ (by rw [h'.size]; omega), hx, ← h.size]
  simp [Array.getD_eq_getD_getElem?]

theorem opOk_of (h : tapeOk t = true) {i : Nat} (hi : i < t.ops.size) : opOk t i = true := by
  unfold tapeOk at h
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem refs_of (h : tapeOk t = true) {i a : Nat} (hi : i < t.ops.size) (ha : a ∈ t.ops[i]!.refs) : a < t.consts.size + i := by
  have := opOk_of h hi
  unfold opOk at this
  rw [Bool.and_eq_true, List.all_eq_true] at this
  simpa using this.1 a ha

/-! ## The canonical values -/

/-- `vals` are, in the world `E`, the tape's values. -/
def Canon (E : World) (vals : Array Atom) : Prop := ∀ k, k < vals.size → (opnd vals k).val E = E.T.getD k 0

theorem opnd_push {vals : Array Atom} {x : Atom} {k : Nat} : opnd (vals.push x) k = if k = vals.size then x else opnd vals k := by
  unfold opnd
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem atx_zero (a : Nat) : atx a 0 = a := by
  unfold atx
  rw [UInt64.add_zero]
  have : (a % 2 ^ 24).toUInt64.toNat = a % 2 ^ 24 := by
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    omega
  omega

theorem pinned_zero {E : World} (hok : tapeOk t = true) {fin : TSt} (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hT : E.T = fin.vals)
    {b : Nat} (hb : b < t.consts.size + t.ops.size) (hp : pinnedAt t b = true) : E.T.getD b 0 = 0 := by
  unfold pinnedAt at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨h0, hp⟩ := hp
  obtain ⟨s, s', h1, h2, h3⟩ := before hrun (i := b - t.consts.size) (by omega)
  rw [← hT] at h1 h2
  split at hp
  · rename_i a lo span ho
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hp
    rw [ho] at h3
    simp only [tstep] at h3
    split at h3
    · rename_i hle
      cases h3
      have := defined h2 h1 rfl
      rw [show t.consts.size + (b - t.consts.size) = b by omega] at this
      rw [this]
      have c0 : ∀ k, k < t.consts.size → t.consts.getD k 1 = 0 → s.v k = 0 := fun k hk hz => by
        rw [h1.v (by omega), hT, (trun_vals _ _ _ hrun).2 k hk]
        simpa [Array.getD_eq_getD_getElem?, hk] using hz
      rw [c0 lo l1 l3, c0 span l2 l4, UInt64.sub_zero] at hle
      exact UInt64.toNat.inj (by have := UInt64.le_iff_toNat_le.mp hle; simpa using this)
    · cases h3
  · cases hp

theorem canonOp_spec {E : World} (hP : E.Ps = Ps) (hM : E.M = M) (hok : tapeOk t = true) {i : Nat} (hi : i < t.ops.size) {s s' : TSt}
    (hs : Before Ps t M E.T i s) (hs' : Before Ps t M E.T (i + 1) s') (hstep : tstep Ps t M s t.ops[i]! = some s') {vals : Array Atom}
    (hn : vals.size = t.consts.size + i) (hv : Canon E vals)
    (hz : ∀ b, b < t.consts.size + i → pinnedAt t b = true → E.T.getD b 0 = 0) : Spec E (canonOp t vals vals.size t.ops[i]!) fun a => a.val E = E.T.getD vals.size 0 := by
  have rd : ∀ a ∈ t.ops[i]!.refs, (opnd vals a).val E = s.v a := fun a ha => by
    have := refs_of hok hi ha
    rw [hv a (by omega), hs.v this]
  have def' : ∀ x, s'.vals = s.vals.push x → E.T.getD vals.size 0 = x := fun x hx => by rw [hn]; exact defined hs' hs hx
  have zero : ∀ b ∈ t.ops[i]!.refs, pinnedAt t b = true → s.v b = 0 := fun b hb hp => by
    have := refs_of hok hi hb
    rw [hs.v this]
    exact hz b this hp
  subst hP; subst hM
  generalize t.ops[i]! = o at *
  cases o <;> simp only [tstep, Option.some.injEq] at hstep <;> simp only [canonOp]
  case nop => subst hstep; exact Spec.pure (def' _ rfl).symm
  case load w a => subst hstep; exact (node_spec _).mono fun r hr => by rw [hr, def' _ rfl]; rfl
  case bin op a b =>
    subst hstep
    exact (bin_spec _ _ _).mono fun r hr => by rw [hr, def' _ rfl, rd a (by simp [FissionOp.refs]), rd b (by simp [FissionOp.refs])]
  case un op a => subst hstep; exact (mkUn_spec _ _).mono fun r hr => by rw [hr, def' _ rfl, rd a (by simp [FissionOp.refs])]
  case call j => exact node_spec _
  case callout k j => exact node_spec _
  case accz => subst hstep; exact Spec.pure (def' _ rfl).symm
  case acca a => subst hstep; exact Spec.pure (def' _ rfl).symm
  case accb a => subst hstep; exact Spec.pure (def' _ rfl).symm
  case acceq => exact node_spec _
  case guard a pol => split at hstep <;> cases hstep; exact Spec.pure (def' _ rfl).symm
  case store w a at' => subst hstep; exact Spec.pure (def' _ rfl).symm
  case out a slot => subst hstep; exact Spec.pure (def' _ rfl).symm
  case roload w a p =>
    split at hstep
    · cases hstep
    · rename_i P hPp
      change (if roBase P ≤ s.v a ∧ (s.v a - roBase P).toNat + w.bytes.toNat ≤ P.ro.size then
        some (s.push (readInput P.ro w (s.v a - roBase P).toNat)) else none) = some s' at hstep
      split at hstep
      · cases hstep
        refine (node_spec _).mono fun r hr => ?_
        rw [hr, def' _ rfl]
        simp only [Node.val, hPp, rd a (by simp [FissionOp.refs])]
      · cases hstep
  case range a b c => split at hstep <;> cases hstep; exact Spec.pure (by rw [def' _ rfl]; exact rd a (by simp [FissionOp.refs]))
  case loadx w at' b =>
    subst hstep
    split
    · rename_i hp
      refine (node_spec _).mono fun r hr => ?_
      rw [hr, def' _ rfl, zero b (by simp [FissionOp.refs]) hp, atx_zero]
      rfl
    · exact (node_spec _).mono fun r hr => by rw [hr, def' _ rfl]; simp only [Node.val, rd b (by simp [FissionOp.refs])]
  case storex w a b at' => subst hstep; exact Spec.pure (def' _ rfl).symm

theorem canon_spec {E : World} (hP : E.Ps = Ps) (hM : E.M = M) (hok : tapeOk t = true) {fin : TSt}
    (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hT : E.T = fin.vals) : ∀ (l : List FissionOp) (i : Nat) (vals : Array Atom),
    t.ops.toList.drop i = l → i ≤ t.ops.size → vals.size = t.consts.size + i → Canon E vals →
    Spec E (canon t l vals) fun out => out.size = t.consts.size + t.ops.size ∧ Canon E out := by
  intro l
  induction l with
  | nil =>
    intro i vals hd hi hn hv
    have : t.ops.size ≤ i := by simpa using List.drop_eq_nil_iff.mp hd
    exact Spec.pure ⟨by omega, hv⟩
  | cons o l ih =>
    intro i vals hd hi hn hv
    have hlt : i < t.ops.size := by
      rcases Nat.lt_or_ge i t.ops.size with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le (by simpa using h)] at hd; cases hd
    have ho : t.ops[i]! = o := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)] at hd
      rw [getElem!_pos t.ops i hlt]
      simpa using (List.cons.inj hd).1
    have hd' : t.ops.toList.drop (i + 1) = l := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)] at hd
      exact (List.cons.inj hd).2
    obtain ⟨s, s', h1, h2, h3⟩ := before hrun hlt
    rw [← hT] at h1 h2
    unfold canon
    have := canonOp_spec hP hM hok hlt h1 h2 h3 hn hv fun b hb hp => pinned_zero hok hrun hT (by omega) hp
    rw [ho] at this
    refine Spec.bind this fun a ha => ih (i + 1) _ hd' hlt (by simp [hn]; omega) fun k hk => ?_
    rw [opnd_push]
    split
    · rename_i e; rw [ha, e]
    · exact hv k (by simp at hk; omega)

/-! ## The guards -/

theorem learn_ok {E : World} {tb : Tab} (ok : Ok E tb) {f : Facts} (hf : FactsOk E f) {x : Atom} {pol : Bool} (h : (x.val E != 0) = pol) :
    FactsOk E (f.learn tb x pol) := by
  have hs := stripZero_sound ok 8 x pol
  unfold Facts.learn
  split
  · exact hf
  · rename_i n p e
    rw [e, h] at hs
    have hn : (E.V n != 0) = p := by
      have : (pol == pol) = true := by simp
      rw [this] at hs
      have : ((Atom.v n).val E != 0) = p := by simpa using hs.symm
      exact this
    have hf1 : FactsOk E { f with truth := f.truth.insert n p } := {
      truth := fun m b hm => by
        simp only [Std.HashMap.getElem?_insert] at hm
        split at hm
        · rename_i e
          obtain rfl : n = m := by simpa using e
          cases hm; exact hn
        · exact hf.truth m b hm
      eqc := hf.eqc }
    dsimp only
    split
    · rename_i m c hg
      exact { hf1 with
        eqc := fun q d hq => by
          simp only [Std.HashMap.getElem?_insert] at hq
          split at hq
          · rename_i e
            obtain rfl : m = q := by simpa using e
            cases hq
            have h1 : E.V n = bit (E.V m == c) := ok.get hg
            rw [h1, bit_ne] at hn
            simpa using hn
          · exact hf.eqc q d hq }
    · exact hf1

theorem factsOf_ok {E : World} {tb : Tab} (ok : Ok E tb) {vals : Array Atom} : ∀ (l : List FissionOp) (f : Facts), FactsOk E f →
    (∀ a pol, .guard a pol ∈ l → ((opnd vals a).val E != 0) = pol) → FactsOk E (factsOf tb vals l f) := by
  intro l
  induction l with
  | nil => intro f hf _; exact hf
  | cons o l ih =>
    intro f hf h
    have rest : ∀ a pol, .guard a pol ∈ l → ((opnd vals a).val E != 0) = pol := fun b q hb => h b q (List.mem_cons_of_mem _ hb)
    cases o with
    | guard a pol => exact ih _ (learn_ok ok hf (h a pol (by simp))) rest
    | _ => exact ih _ hf rest

theorem mem_ops {o : FissionOp} (h : o ∈ t.ops.toList) : ∃ i, i < t.ops.size ∧ t.ops[i]! = o := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have hi : i < t.ops.size := by simpa using hi
  exact ⟨i, hi, by rw [getElem!_pos t.ops i hi]; simpa using e⟩

/-- The guards and ranges that held. -/
theorem held {fin : TSt} (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hok : tapeOk t = true) :
    (∀ a pol, .guard a pol ∈ t.ops.toList → (fin.vals.getD a 0 != 0) = pol ∧ a < t.consts.size + t.ops.size) ∧
      ∀ a b c, .range a b c ∈ t.ops.toList → fin.vals.getD a 0 - fin.vals.getD b 0 ≤ fin.vals.getD c 0 ∧ a < t.consts.size + t.ops.size ∧
        b < t.consts.size + t.ops.size ∧ c < t.consts.size + t.ops.size := by
  constructor
  · intro a pol hm
    obtain ⟨i, hi, e⟩ := mem_ops hm
    obtain ⟨s, s', h1, h2, h3⟩ := before hrun hi
    have ha := refs_of hok hi (a := a) (by rw [e]; simp [FissionOp.refs])
    rw [e] at h3
    simp only [tstep] at h3
    split at h3
    · rename_i hg; rw [h1.v ha] at hg; exact ⟨hg, by omega⟩
    · cases h3
  · intro a b c hm
    obtain ⟨i, hi, e⟩ := mem_ops hm
    obtain ⟨s, s', h1, h2, h3⟩ := before hrun hi
    have ha := refs_of hok hi (a := a) (by rw [e]; simp [FissionOp.refs])
    have hb := refs_of hok hi (a := b) (by rw [e]; simp [FissionOp.refs])
    have hc := refs_of hok hi (a := c) (by rw [e]; simp [FissionOp.refs])
    rw [e] at h3
    simp only [tstep] at h3
    split at h3
    · rename_i hg; rw [h1.v ha, h1.v hb, h1.v hc] at hg; exact ⟨hg, by omega, by omega, by omega⟩
    · cases h3

/-! ## The calls -/

theorem callsOf_mem {vals : Array Atom} {c : CanonCall} (h : c ∈ callsOf t vals) : ∃ i j, i < t.ops.size ∧ t.ops[i]! = .call j ∧
    c = { spec := t.calls.getD j default, at' := t.consts.size + i, regs := (t.calls.getD j default).regs.map (opnd vals),
          ins := (t.calls.getD j default).ins.map fun q => opnd vals q.2.2 } := by
  unfold callsOf at h
  rw [List.mem_filterMap] at h
  obtain ⟨i, hi, h⟩ := h
  split at h
  · rename_i j hj
    cases h
    exact ⟨i, j, List.mem_range.mp hi, hj, rfl⟩
  · cases h

/-- What the tape's values say of its call `m`. -/
theorem callsEval {E : World} (hP : E.Ps = Ps) (hM : E.M = M) (hok : tapeOk t = true) {fin : TSt}
    (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hT : E.T = fin.vals) {vals : Array Atom}
    (hn : vals.size = t.consts.size + t.ops.size) (hv : Canon E vals) {X : XEnv} (hX : X.calls = (callsOf t vals).toArray) :
    ∀ m, m < X.calls.size → ∃ k r0 outs, (X.calls[m]!.spec).eval Ps (X.calls[m]!.regs.map (Atom.val E)) (X.calls[m]!.ins.map (Atom.val E)) = some (k, r0, outs) ∧
      E.T.getD X.calls[m]!.at' 0 = r0 ∧ (∀ i, i < X.calls[m]!.spec.nres → E.T.getD (X.calls[m]!.at' + 1 + i) 0 = outs.getD i 0) ∧
      E.T.getD (X.calls[m]!.at' + 1 + X.calls[m]!.spec.nres) 0 = k.toUInt64 ∧ (X.calls[m]!.spec.derive.isNone || (X.calls[m]!.spec.outs.size == 4 && X.calls[m]!.spec.rets.isEmpty)) = true := by
  intro m hm
  have hmem : X.calls[m]! ∈ callsOf t vals := by
    have := getElem!_mem' hm
    rw [hX] at this ⊢
    simpa using this
  obtain ⟨i, j, hi, hop, hc⟩ := callsOf_mem hmem
  rw [hc]
  dsimp only
  have hopk := opOk_of hok hi
  unfold opOk at hopk
  rw [hop, Bool.and_eq_true] at hopk
  have hopk := hopk.2
  dsimp only at hopk
  cases hcj : t.calls[j]? with
  | none => rw [hcj] at hopk; cases hopk
  | some c =>
    rw [hcj] at hopk
    dsimp only at hopk
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hopk
    obtain ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩ := hopk
    have hcd : t.calls.getD j default = c := by rw [Array.getD_eq_getD_getElem?, hcj]; rfl
    rw [hcd]
    obtain ⟨s, s', h1, h2, h3⟩ := before hrun hi
    rw [← hT] at h1 h2
    rw [hop] at h3
    simp only [tstep, hcj] at h3
    cases hr : c.eval Ps (c.regs.map s.v) (c.ins.map fun q => s.v q.2.2) with
    | none => rw [hr] at h3; cases h3
    | some q =>
      obtain ⟨k, r0, outs⟩ := q
      rw [hr] at h3
      cases h3
      have e1 : (c.regs.map (opnd vals)).map (Atom.val E) = c.regs.map s.v := by
        rw [Array.map_map]
        refine Array.map_congr_left fun a ha => ?_
        have := k1 a (Array.mem_toList_iff.mpr ha)
        show (opnd vals a).val E = _
        rw [hv a (by omega), h1.v this]
      have e2 : (c.ins.map fun q => opnd vals q.2.2).map (Atom.val E) = c.ins.map fun q => s.v q.2.2 := by
        rw [Array.map_map]
        refine Array.map_congr_left fun a ha => ?_
        have := k2 a (Array.mem_toList_iff.mpr ha)
        show (opnd vals a.2.2).val E = _
        rw [hv _ (by omega), h1.v this]
      -- the results that follow
      have after : ∀ q, q ≤ c.nres + 1 → ∃ s2, Before Ps t M E.T (i + 1 + q) s2 ∧ s2.outs = outs ∧ s2.steps = k := by
        intro q
        induction q with
        | zero => intro _; exact ⟨_, h2, rfl, rfl⟩
        | succ q ih =>
          intro hq
          obtain ⟨s2, g1, g2, g3⟩ := ih (by omega)
          have hop2 := k3 q (List.mem_range.mpr (by omega))
          have hlt : i + 1 + q < t.ops.size := (Array.getElem?_eq_some_iff.mp hop2).1
          have hop3 : t.ops[i + 1 + q]! = .callout q j := by rw [getElem!_pos t.ops _ hlt]; exact (Array.getElem?_eq_some_iff.mp hop2).2
          obtain ⟨s3, s4, b1, b2, b3⟩ := before hrun hlt
          have : s3 = s2 := by have := b1.run.symm.trans g1.run; exact Option.some.inj this
          subst this
          rw [hop3] at b3
          cases b3
          rw [← hT] at b2
          exact ⟨_, b2, g2, g3⟩
      have value : ∀ q, q ≤ c.nres → E.T.getD (t.consts.size + i + 1 + q) 0 = if q < c.nres then outs.getD q 0 else k.toUInt64 := by
        intro q hq
        obtain ⟨s2, g1, g2, g3⟩ := after q (by omega)
        have hop2 := k3 q (List.mem_range.mpr (by omega))
        have hlt : i + 1 + q < t.ops.size := (Array.getElem?_eq_some_iff.mp hop2).1
        have hop3 : t.ops[i + 1 + q]! = .callout q j := by rw [getElem!_pos t.ops _ hlt]; exact (Array.getElem?_eq_some_iff.mp hop2).2
        obtain ⟨s3, s4, b1, b2, b3⟩ := before hrun hlt
        have : s3 = s2 := by have := b1.run.symm.trans g1.run; exact Option.some.inj this
        subst this
        rw [hop3] at b3
        cases b3
        rw [← hT] at b2
        have := defined b2 g1 rfl
        rw [show t.consts.size + i + 1 + q = t.consts.size + (i + 1 + q) by omega, this, hcd, g2, g3]
      refine ⟨k, r0, outs, by rw [e1, e2]; exact hr, defined h2 h1 rfl, fun q hq => ?_, ?_⟩
      · rw [value q (by omega), if_pos hq]
      · exact ⟨by rw [value _ (Nat.le_refl _), if_neg (Nat.lt_irrefl _)], k0⟩

/-! ## The windows -/

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some b := by
  intro l
  induction l with
  | nil => intro r h b hb; simp at h; subst h; cases hb
  | cons a l ih =>
    intro r h b hb
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, by simp, h1⟩
    · obtain ⟨a', g1, g2⟩ := ih h2 b hb
      exact ⟨a', List.mem_cons_of_mem _ g1, g2⟩

theorem toInt_nonpos {x : UInt64} (h : x.toInt64.toInt ≤ 0) : (x.toNat : Int) = x.toInt64.toInt ∨ (x.toNat : Int) = x.toInt64.toInt + 2 ^ 64 := by
  have e : x.toInt64.toInt = (x.toNat : Int).bmod (2 ^ 64) := by
    rw [show x.toInt64 = Int64.ofUInt64 x from rfl]
    show x.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_bmod]
    rfl
  rw [e] at h ⊢
  have := x.toNat_lt
  rw [Int.bmod_def] at h ⊢
  split <;> omega

/-- The displacement of a window whose RANGE held. -/
def deltaOf (E : World) (W : Win) : Int :=
  if (W.d.val E).toNat < 2 ^ 63 then ((W.d.val E).toNat : Int) else ((W.d.val E).toNat : Int) - 2 ^ 64

theorem winAt_ok {E : World} {tb : Tab} (ok : Ok E tb) {h : WinHint} {d : Atom} {W : Win} (hW : winAt tb h d = some W)
    (hr : d.val E - h.lo ≤ h.span) : WinOk E W (deltaOf E W) ∧ W.d = d := by
  unfold winAt at hW
  dsimp only at hW
  split at hW
  · cases hW
  · rename_i r hroot
    split at hW
    · rename_i hc
      cases hW
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
      have hd : d.val E = r.val E - h.root := by
        split at hroot
        · rename_i e; cases hroot; rw [e]; simp
        · split at hroot
          · rename_i r' r0 hg
            split at hroot
            · rename_i e
              cases hroot
              rw [ok.get hg, ← e]
              rfl
            · cases hroot
          · cases hroot
      have hl := toInt_nonpos c5
      have hu := UInt64.le_iff_toNat_le.mp hr
      have hdn : (d.val E).toNat = (h.lo.toNat + (d.val E - h.lo).toNat) % 2 ^ 64 := by
        rw [← UInt64.toNat_add]; congr 1; grind
      have b1 := h.lo.toNat_lt
      have b2 := h.span.toNat_lt
      have b3 := (d.val E - h.lo).toNat_lt
      unfold slotOf at c3 c4
      generalize h.lo.toInt64.toInt = l at *
      generalize (d.val E - h.lo).toNat = u at *
      -- the reach is less than a slot
      have s1 := Nat.div_add_mod h.first (2 ^ 24)
      have s2 := Nat.mod_lt h.first (show 0 < 2 ^ 24 by decide)
      have s3 := Nat.div_add_mod ((h.first : Int) + l).toNat (2 ^ 24)
      have s4 := Nat.div_add_mod ((h.last : Int) + l + h.span.toNat).toNat (2 ^ 24)
      have s5 := Nat.mod_lt ((h.last : Int) + l + h.span.toNat).toNat (show 0 < 2 ^ 24 by decide)
      rw [c3] at s3
      rw [c4] at s4
      have hdelta : (if (d.val E).toNat < 2 ^ 63 then ((d.val E).toNat : Int) else ((d.val E).toNat : Int) - 2 ^ 64) = l + u := by
        split <;> omega
      refine ⟨?_, rfl⟩
      unfold deltaOf
      dsimp only
      rw [hdelta]
      exact {
        d := hd
        disp := by dsimp only; omega
        lt := c1
        low := by dsimp only; omega
        high := by dsimp only; omega
        zlo := by dsimp only; omega
        zhi := by dsimp only; omega
        slo := by unfold slotOf; exact c3
        shi := by unfold slotOf; exact c4 }
    · cases hW

theorem winOf_ok {E : World} {tb : Tab} (ok : Ok E tb) {vals : Array Atom} {ops : List FissionOp}
    (hr : ∀ a b c, .range a b c ∈ ops → (opnd vals a).val E - (opnd vals b).val E ≤ (opnd vals c).val E) {h : WinHint} {W : Win}
    (hW : winOf ops tb vals h = some W) : WinOk E W (deltaOf E W) := by
  unfold winOf at hW
  split at hW
  · cases hW
  · rename_i W0 l hl
    have hm : W ∈ (rangesOf vals h ops).eraseDups.filterMap (winAt tb h) := by
      rw [hl]
      cases hW
      rw [List.getD_eq_getElem?_getD]
      cases hq : (W0 :: l)[h.nth]? with
      | some x => exact List.mem_of_getElem? hq
      | none =>
        cases l with
        | nil => simp
        | cons a l => simp only [Option.getD_none, List.getLastD_cons]; exact List.mem_cons_of_mem _ (by
            cases l with
            | nil => simp
            | cons b l => simp only [List.getLastD_cons]; exact List.mem_cons_of_mem _ (List.getLastD_mem_cons ..))
    rw [List.mem_filterMap] at hm
    obtain ⟨d, hd, hWd⟩ := hm
    have hd : d ∈ rangesOf vals h ops := by simpa using hd
    unfold rangesOf at hd
    rw [List.mem_filterMap] at hd
    obtain ⟨o, ho, hd⟩ := hd
    split at hd
    · rename_i a b c
      split at hd
      · rename_i hc
        cases hd
        have := hr a b c ho
        rw [hc.1, hc.2] at this
        exact (winAt_ok ok hWd this).1
      · cases hd
    · cases hd

theorem WinOk.bounds {E : World} {W : Win} {δ : Int} (h : WinOk E W δ) : -(2 ^ 24 : Int) < δ ∧ δ < 2 ^ 24 ∧ W.hi - W.lo < 2 ^ 24 + 1 := by
  have h1 := h.low
  have h2 := h.high
  have h3 := h.slo
  have h4 := h.shi
  have h5 := h.lt
  have h6 := h.zlo
  have h7 := h.zhi
  unfold slotOf at h3 h4
  have s1 := Nat.div_add_mod W.lo (2 ^ 24)
  have s2 := Nat.mod_lt W.lo (show 0 < 2 ^ 24 by decide)
  have s3 := Nat.div_add_mod W.zlo (2 ^ 24)
  have s4 := Nat.div_add_mod W.zhi (2 ^ 24)
  have s5 := Nat.mod_lt W.zhi (show 0 < 2 ^ 24 by decide)
  rw [h3] at s3
  rw [h4] at s4
  exact ⟨by omega, by omega, by omega⟩

theorem tied_spec {E : World} {F : Facts} (hF : FactsOk E F) {p q : Win} (hp : p.d.val E = p.root.val E - p.r0) (hq : q.d.val E = q.root.val E - q.r0) :
    Spec E (tied F p q) fun b => b = true → p.d.val E = q.d.val E := by
  unfold tied
  split
  · rename_i e; exact Spec.pure fun _ => by rw [e]
  · split
    · exact Spec.pure fun h => by cases h
    · refine Spec.bind (bin_spec _ _ _) fun x hx => Spec.bind (bin_spec _ _ _) fun a ha => Spec.bind Spec.table fun t ok => ?_
      split
      · rename_i hd
        refine Spec.pure fun _ => ?_
        have := Facts.decide_sound hF ok hd
        rw [ha, hx] at this
        simp only [BinOp.eval, Atom.val_k, bit_ne, beq_iff_eq] at this
        rw [hp, hq]
        grind
      · refine Spec.bind (bin_spec _ _ _) fun y hy => Spec.bind (bin_spec _ _ _) fun b hb => Spec.bind Spec.table fun t ok => Spec.pure fun hd => ?_
        have hd := of_decide_eq_true hd
        have := Facts.decide_sound hF ok hd
        rw [hb, hy] at this
        simp only [BinOp.eval, Atom.val_k, bit_ne, beq_iff_eq] at this
        rw [hp, hq]
        grind

theorem mem_pairs {n i j : Nat} : (i, j) ∈ pairs n ↔ i < n ∧ j < i := by
  unfold pairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h1, b, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨i, h1, j, h2, rfl, rfl⟩

/-- Every window has a representative that moves with it. -/
def RepsOk (E : World) (ws : Array Win) (reps : List Nat) : Prop :=
  reps.length = ws.size ∧ ∀ i, i < ws.size → reps.getD i 0 < ws.size ∧ ws[reps.getD i 0]!.d.val E = ws[i]!.d.val E

theorem repsOf_spec {E : World} {F : Facts} (hF : FactsOk E F) {ws : Array Win} (hw : ∀ i, i < ws.size → ws[i]!.d.val E = ws[i]!.root.val E - ws[i]!.r0) :
    ∀ (l : List (Nat × Nat)) (reps : List Nat), (∀ q ∈ l, q.1 < ws.size ∧ q.2 < ws.size) → RepsOk E ws reps → Spec E (repsOf F ws l reps) (RepsOk E ws) := by
  intro l
  induction l with
  | nil => intro reps _ h; exact Spec.pure h
  | cons q l ih =>
    intro reps hl h
    obtain ⟨i, j⟩ := q
    obtain ⟨hi, hj⟩ := hl (i, j) (by simp)
    dsimp only at hi hj
    have hl' : ∀ q ∈ l, q.1 < ws.size ∧ q.2 < ws.size := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    unfold repsOf
    dsimp only
    split
    · exact ih reps hl' h
    · refine Spec.bind (tied_spec hF (hw i hi) (hw j hj)) fun b hb => ?_
      split
      · rename_i hbt
        refine ih _ hl' ⟨by simp [h.1], fun m hm => ?_⟩
        have hm' : m < reps.length := by rw [h.1]; exact hm
        have e : (reps.map fun r => if r = reps.getD i 0 then reps.getD j 0 else r).getD m 0 =
            if reps.getD m 0 = reps.getD i 0 then reps.getD j 0 else reps.getD m 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm']
        rw [e]
        split
        · rename_i hr
          refine ⟨(h.2 j hj).1, ?_⟩
          rw [(h.2 j hj).2, ← hb hbt, ← (h.2 i hi).2, ← hr, (h.2 m hm).2]
        · exact h.2 m hm
      · exact ih reps hl' h

theorem withReps_get {ws : Array Win} {reps : List Nat} {i : Nat} (hi : i < ws.size) :
    (withReps ws reps)[i]! = { ws[i]! with rep := reps.getD i i } := by
  unfold withReps
  rw [getElem!_pos _ i (by simp [hi])]
  simp

theorem withReps_size {ws : Array Win} {reps : List Nat} : (withReps ws reps).size = ws.size := by simp [withReps]

theorem emod_sub {a b : Nat} {A B : Int} (ha : (a : Int) = A % 2 ^ 64) (hb : (b : Int) = B % 2 ^ 64) :
    (((2 ^ 64 - b + a) % 2 ^ 64 : Nat) : Int) = (A - B) % 2 ^ 64 := by omega

theorem far_arith {w lp lq : Nat} {z : Int} (hw : (w : Int) = z % 2 ^ 64) (z1 : -(2 ^ 26) < z) (z2 : z < 2 ^ 26) (l1 : 0 < lp) (l2 : lp < 2 ^ 25)
    (l3 : 0 < lq) (l4 : lq < 2 ^ 25)
    (h : (2 ^ 64 - lp % 2 ^ 64 + w) % 2 ^ 64 ≤ (2 ^ 64 - lq % 2 ^ 64 + (2 ^ 64 - lp % 2 ^ 64 + 0) % 2 ^ 64) % 2 ^ 64) : (lp : Int) ≤ z ∨ z + lq ≤ 0 := by
  rw [Nat.mod_eq_of_lt (a := lp) (by omega), Nat.mod_eq_of_lt (a := lq) (by omega)] at h
  rw [show (2 ^ 64 - lp + 0) % 2 ^ 64 = 2 ^ 64 - lp by omega, show (2 ^ 64 - lq + (2 ^ 64 - lp)) % 2 ^ 64 = 2 ^ 64 - lq - lp by omega] at h
  by_cases hz : 0 ≤ z
  · have : (w : Int) = z := by omega
    omega
  · have : (w : Int) = z + 2 ^ 64 := by omega
    omega

theorem word_disp {lo D : Nat} {δ : Int} (h : (D : Int) = δ ∨ (D : Int) = δ + 2 ^ 64) : (((lo % 2 ^ 64 + D) % 2 ^ 64 : Nat) : Int) = (lo + δ) % 2 ^ 64 := by omega

theorem apart_spec {E : World} {F : Facts} (hF : FactsOk E F) {p q : Win} {δp δq : Int} (hp : WinOk E p δp) (hq : WinOk E q δq) :
    Spec E (apart F p q) fun b => b = true → (p.hi : Int) + δp ≤ q.lo + δq ∨ (q.hi : Int) + δq ≤ p.lo + δp := by
  have p1 := hp.low; have p2 := hp.high; have p3 := hp.lt; have q1 := hq.low; have q2 := hq.high; have q3 := hq.lt
  unfold apart
  split
  · rename_i hc
    refine Spec.pure fun _ => ?_
    rcases hc with h | h | h
    · -- different slots
      have s1 := hp.slo; have s2 := hp.shi; have s3 := hq.slo; have s4 := hq.shi
      unfold slotOf at h s1 s2 s3 s4
      have a1 := Nat.div_add_mod p.zlo (2 ^ 24)
      have a2 := Nat.div_add_mod p.zhi (2 ^ 24)
      have a3 := Nat.div_add_mod q.zlo (2 ^ 24)
      have a4 := Nat.div_add_mod q.zhi (2 ^ 24)
      have b1 := Nat.mod_lt p.zlo (show 0 < 2 ^ 24 by decide)
      have b2 := Nat.mod_lt p.zhi (show 0 < 2 ^ 24 by decide)
      have b3 := Nat.mod_lt q.zlo (show 0 < 2 ^ 24 by decide)
      have b4 := Nat.mod_lt q.zhi (show 0 < 2 ^ 24 by decide)
      rw [s1] at a1; rw [s2] at a2; rw [s3] at a3; rw [s4] at a4
      rcases Nat.lt_or_gt_of_ne h with g | g
      · left; omega
      · right; omega
    · left; omega
    · right; omega
  · rename_i hc
    simp only [not_or, Decidable.not_not] at hc
    refine Spec.bind (bin_spec _ _ _) fun x hx => Spec.bind (bin_spec _ _ _) fun d hd => Spec.bind (bin_spec _ _ _) fun c hc' =>
      Spec.bind Spec.table fun t ok => Spec.pure fun hb => ?_
    have h := Facts.decide_sound hF ok (of_decide_eq_true hb)
    rw [hc', hd, hx] at h
    simp only [BinOp.eval, Atom.val_k, bit_ne] at h
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
    obtain ⟨u1, u2, u3⟩ := hp.bounds
    obtain ⟨v1, v2, v3⟩ := hq.bounds
    have dp := hp.disp
    have dq := hq.disp
    -- the two places, as words
    have key : q.root.val E - p.root.val E + (q.lo.toUInt64 - q.r0 - (p.lo.toUInt64 - p.r0) - (p.hi - p.lo).toUInt64) =
        (q.lo.toUInt64 + q.d.val E) - (p.lo.toUInt64 + p.d.val E) - (p.hi - p.lo).toUInt64 := by
      rw [hp.d, hq.d]; grind
    rw [key] at h
    have t1 := (q.d.val E).toNat_lt
    have t2 := (p.d.val E).toNat_lt
    simp only [UInt64.toNat_sub, UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat'] at h
    have sl := hc.1
    unfold slotOf at sl
    have a1 := Nat.div_add_mod p.lo (2 ^ 24)
    have a2 := Nat.div_add_mod q.lo (2 ^ 24)
    have b1 := Nat.mod_lt p.lo (show 0 < 2 ^ 24 by decide)
    have b2 := Nat.mod_lt q.lo (show 0 < 2 ^ 24 by decide)
    rw [sl] at a1
    change _ ≤ (2 ^ 64 - (q.hi - q.lo) % 2 ^ 64 + (2 ^ 64 - (p.hi - p.lo) % 2 ^ 64 + 0) % 2 ^ 64) % 2 ^ 64 at h
    have near : (p.lo : Int) - q.lo < 2 ^ 24 ∧ (q.lo : Int) - p.lo < 2 ^ 24 := ⟨by omega, by omega⟩
    have hw := emod_sub (word_disp (lo := q.lo) dq) (word_disp (lo := p.lo) dp)
    generalize (2 ^ 64 - (p.lo % 2 ^ 64 + (p.d.val E).toNat) % 2 ^ 64 + (q.lo % 2 ^ 64 + (q.d.val E).toNat) % 2 ^ 64) % 2 ^ 64 = w at h hw
    clear a1 a2 b1 b2 sl hc key t1 t2 dp dq
    have := far_arith hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    omega

theorem allApart_spec {E : World} {F : Facts} (hF : FactsOk E F) {ws : Array Win} {δ : Nat → Int} (hw : ∀ i, i < ws.size → WinOk E ws[i]! (δ i)) :
    ∀ l : List (Nat × Nat), (∀ q ∈ l, q.1 < ws.size ∧ q.2 < ws.size) → Spec E (allApart F ws l) fun _ => ∀ q ∈ l,
      (ws[q.1]!.wrote ∨ ws[q.2]!.wrote) → ws[q.1]!.rep ≠ ws[q.2]!.rep →
      (ws[q.2]!.hi : Int) + δ q.2 ≤ ws[q.1]!.lo + δ q.1 ∨ (ws[q.1]!.hi : Int) + δ q.1 ≤ ws[q.2]!.lo + δ q.2 := by
  intro l
  induction l with
  | nil => intro _; exact Spec.pure fun q hq => by cases hq
  | cons q l ih =>
    intro hl
    obtain ⟨i, j⟩ := q
    obtain ⟨hi, hj⟩ := hl (i, j) (by simp)
    dsimp only at hi hj
    have hl' : ∀ q ∈ l, q.1 < ws.size ∧ q.2 < ws.size := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    unfold allApart
    split
    · refine Spec.bind (apart_spec hF (hw j hj) (hw i hi)) fun b hb => Spec.guard fun hbt => (ih hl').mono fun _ h q hq => ?_
      rcases List.mem_cons.mp hq with rfl | hq
      · exact fun _ _ => hb hbt
      · exact h q hq
    · rename_i hn
      refine (ih hl').mono fun _ h q hq => ?_
      rcases List.mem_cons.mp hq with rfl | hq
      · exact fun h1 h2 => absurd ⟨h1, h2⟩ hn
      · exact h q hq

theorem winsOk {E : World} {ws : Array Win} (hw : ∀ i, i < ws.size → WinOk E ws[i]! (deltaOf E ws[i]!)) {reps : List Nat} (hr : RepsOk E ws reps)
    (ha : ∀ q ∈ pairs (withReps ws reps).size, ((withReps ws reps)[q.1]!.wrote ∨ (withReps ws reps)[q.2]!.wrote) →
      (withReps ws reps)[q.1]!.rep ≠ (withReps ws reps)[q.2]!.rep →
      ((withReps ws reps)[q.2]!.hi : Int) + deltaOf E ws[q.2]! ≤ (withReps ws reps)[q.1]!.lo + deltaOf E ws[q.1]! ∨
        ((withReps ws reps)[q.1]!.hi : Int) + deltaOf E ws[q.1]! ≤ (withReps ws reps)[q.2]!.lo + deltaOf E ws[q.2]!) :
    WinsOk E (withReps ws reps) fun i => deltaOf E ws[i]! where
  ok w h := by
    rw [withReps_size] at h
    rw [withReps_get h]
    have := hw w h
    exact ⟨this.d, this.disp, this.lt, this.low, this.high, this.zlo, this.zhi, this.slo, this.shi⟩
  rep w h := by
    rw [withReps_size] at h
    have hg : reps.getD w w = reps.getD w 0 := by
      have : w < reps.length := by rw [hr.1]; exact h
      simp [List.getD_eq_getElem?_getD, this]
    obtain ⟨h1, h2⟩ := hr.2 w h
    rw [withReps_get h, withReps_size]
    dsimp only
    rw [hg, withReps_get h1]
    exact ⟨h1, by unfold deltaOf; rw [h2], h2⟩
  apart w v h1 h2 hne hwr := by
    have := ha
    rcases Nat.lt_trichotomy w v with g | g | g
    · rcases ha (v, w) (mem_pairs.mpr ⟨h2, g⟩) (hwr.symm) (Ne.symm hne) with k | k
      · exact .inl k
      · exact .inr k
    · subst g; exact absurd rfl hne
    · rcases ha (w, v) (mem_pairs.mpr ⟨h1, g⟩) hwr hne with k | k
      · exact .inr k
      · exact .inl k

/-! ## Compute units -/

def Lin.val (E : World) (l : Lin) : UInt64 := l.c + (l.t.map fun q => q.2 * E.V q.1).foldr (· + ·) 0

theorem addTerm_val (E : World) (n : Nat) (k : UInt64) : ∀ l : List (Nat × UInt64),
    ((Lin.addTerm n k l).map fun q => q.2 * E.V q.1).foldr (· + ·) 0 = (l.map fun q => q.2 * E.V q.1).foldr (· + ·) 0 + k * E.V n
  | [] => by simp [Lin.addTerm]
  | (m, j) :: l => by
    unfold Lin.addTerm
    split
    · rename_i e
      subst e
      simp only [List.map_cons, List.foldr_cons]
      grind
    · simp only [List.map_cons, List.foldr_cons, addTerm_val E n k l]
      grind

theorem Lin.add_val {E : World} {tb : Tab} (ok : Ok E tb) : ∀ (d : Nat) (l : Lin) (k : UInt64) (x : Atom),
    (Lin.add tb d l k x).val E = l.val E + k * x.val E := by
  intro d
  induction d with
  | zero =>
    intro l k x
    cases x with
    | k v => simp only [Lin.add, Lin.val, Atom.val_k]; grind
    | v n => simp only [Lin.add, Lin.val, addTerm_val]; show _ = _ + k * E.V n; grind
  | succ d ih =>
    intro l k x
    cases x with
    | k v => simp only [Lin.add, Lin.val, Atom.val_k]; grind
    | v n =>
      simp only [Lin.add]
      split
      · rename_i a b hn
        rw [ih, ih, show (Atom.v n).val E = a.val E + b.val E from ok n _ hn]
        grind
      · rename_i a b hn
        rw [ih, ih, show (Atom.v n).val E = a.val E - b.val E from ok n _ hn]
        grind
      · rename_i a c hn
        rw [ih, show (Atom.v n).val E = a.val E * c from ok n _ hn]
        grind
      · simp only [Lin.val, addTerm_val]; show _ = _ + k * E.V n; grind

theorem natSum64 : ∀ l : List Nat, (l.sum).toUInt64 = (l.map Nat.toUInt64).foldr (· + ·) 0
  | [] => rfl
  | a :: l => by simp only [List.sum_cons, List.map_cons, List.foldr_cons, ← natSum64 l, Nat.toUInt64_eq, UInt64.ofNat_add]

theorem chargeLin_val {E : World} {tb : Tab} (ok : Ok E tb) {τ : XSt} {l : Lin} (h : chargeLin tb τ = some l) :
    l.val E = (charge E τ).toUInt64 := by
  unfold chargeLin at h
  split at h
  · rename_i hb
    cases h
    have hops : ∀ (hs : List (Atom × Nat)) (l : Lin), (hs.all fun h => isBool tb 4 h.1) = true →
        (hs.foldl (fun l h => Lin.add tb 64 { l with c := l.c + h.2.toUInt64 } (0 - h.2.toUInt64) h.1) l).val E =
          l.val E + (hs.map fun (h : Atom × Nat) => if h.1.val E = 0 then h.2 else 0).sum.toUInt64 := by
      intro hs
      induction hs with
      | nil => intro l _; simp
      | cons q hs ih =>
        intro l hb
        rw [List.all_cons, Bool.and_eq_true] at hb
        rw [List.foldl_cons, ih _ hb.2, Lin.add_val ok]
        simp only [List.map_cons, List.sum_cons, Nat.toUInt64_eq, UInt64.ofNat_add]
        have : ({ l with c := l.c + UInt64.ofNat q.2 } : Lin).val E = l.val E + UInt64.ofNat q.2 := by simp only [Lin.val]; grind
        rw [this]
        rcases isBool_sound ok _ _ hb.1 with e | e
        · rw [if_pos e, e]; grind
        · rw [if_neg (by rw [e]; decide), e, show UInt64.ofNat 0 = 0 from rfl]; grind
    have calls : ∀ (cs : List Atom) (l : Lin), (cs.foldl (fun l x => Lin.add tb 64 l 1 x) l).val E =
        l.val E + (cs.map fun (c : Atom) => (c.val E).toNat).sum.toUInt64 := by
      intro cs
      induction cs with
      | nil => intro l; simp
      | cons q cs ih =>
        intro l
        rw [List.foldl_cons, ih, Lin.add_val ok]
        simp only [List.map_cons, List.sum_cons, Nat.toUInt64_eq, UInt64.ofNat_add, UInt64.ofNat_toNat]
        grind
    rw [calls, hops _ _ hb]
    simp only [charge, Lin.val, List.map_nil, List.foldr_nil, Nat.toUInt64_eq, UInt64.ofNat_add]
    grind
  · cases h

theorem callsOk {E : World} (hP : E.Ps = Ps) (hM : E.M = M) (hok : tapeOk t = true) {fin : TSt}
    (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hT : E.T = fin.vals) {vals : Array Atom}
    (hn : vals.size = t.consts.size + t.ops.size) (hv : Canon E vals) {X : XEnv} (hX : X.calls = (callsOf t vals).toArray) (hXP : X.Ps = Ps) :
    CallsOk E X := by
  intro m hm hd P hPm
  obtain ⟨k, r0, outs, h1, h2, h3, h4, -⟩ := callsEval hP hM hok hrun hT hn hv hX m hm
  unfold CallSpec.eval at h1
  rw [hd] at h1
  dsimp only at h1
  rw [← hXP, hPm, Option.bind_some] at h1
  exact ⟨k, r0, outs, h1, h2, h3, h4⟩

theorem derivesOk {E : World} (hP : E.Ps = Ps) (hM : E.M = M) (hok : tapeOk t = true) {fin : TSt}
    (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hT : E.T = fin.vals) {vals : Array Atom}
    (hn : vals.size = t.consts.size + t.ops.size) (hv : Canon E vals) {X : XEnv} (hX : X.calls = (callsOf t vals).toArray) :
    DerivesOk E X := by
  intro m hm f n hd
  obtain ⟨k, r0, outs, h1, h2, h3, h4, h5⟩ := callsEval hP hM hok hrun hT hn hv hX m hm
  unfold CallSpec.eval at h1
  rw [hd] at h1 h5
  have h5 : X.calls[m]!.spec.nres = 4 := by
    simp only [Option.isNone_some, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h5
    unfold CallSpec.nres; rw [h5.1, h5.2]; rfl
  rw [h5] at h3 h4
  exact ⟨k, r0, outs, h1, h2, h3, h4⟩

theorem replayLimit_le : replayLimit ≤ callLimit := by decide

/-- A call takes no more than its limit. -/
theorem eval_le {Ps : Array Prog} {c : CallSpec} {rv iv : Array UInt64} {k : Nat} {r0 : UInt64} {outs : Array UInt64} (h : c.eval Ps rv iv = some (k, r0, outs)) : k ≤ callLimit := by
  unfold CallSpec.eval at h
  split at h
  · unfold deriveWords at h
    dsimp only at h
    have hu : pdaUnits.toNat = 1500 := rfl
    split at h
    · split at h
      · split at h
        · rename_i hc
          cases h
          rw [hu]
          unfold callLimit
          omega
        · cases h
      · cases h
    · split at h
      · cases h
        unfold callLimit
        omega
      · cases h
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨P, -, hr⟩ := h
    unfold replay at hr
    rw [Option.map_eq_some_iff] at hr
    obtain ⟨⟨k2, t⟩, hrun, he⟩ := hr
    cases he
    exact Nat.le_trans (by simpa using rrun_le _ _ _ _ _ hrun) replayLimit_le

theorem steps_le : ∀ (l : List FissionOp) (s s' : TSt), trun Ps t M l s = some s' → s.steps ≤ callLimit → s'.steps ≤ callLimit := by
  intro l
  induction l with
  | nil => intro s s' h hs; cases h; exact hs
  | cons o l ih =>
    intro s s' h hs
    simp only [trun, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    refine ih _ _ h2 ?_
    cases o <;> simp only [tstep, Option.some.injEq] at h1 <;> first | (subst h1; exact hs) | skip
    · split at h1
      · cases h1
      · split at h1
        · cases h1
        · rename_i k r0 outs hr
          cases h1
          exact eval_le hr
    · split at h1 <;> cases h1; exact hs
    · rename_i w a p
      split at h1
      · cases h1
      · rename_i P _
        change (if roBase P ≤ s.v a ∧ (s.v a - roBase P).toNat + w.bytes.toNat ≤ P.ro.size then
          some (s.push (readInput P.ro w (s.v a - roBase P).toNat)) else none) = some s1 at h1
        split at h1 <;> cases h1; exact hs
    · split at h1 <;> cases h1; exact hs

theorem isSteps_le {E : World} {tb : Tab} (ok : Ok E tb) {fin : TSt} (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin)
    (hT : E.T = fin.vals) {x : Atom} (h : isSteps t tb x = true) : (x.val E).toNat ≤ callLimit := by
  unfold isSteps at h
  split at h
  · rename_i i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    split at h3
    · rename_i k j hop
      have hk : (t.calls.getD j default).nres ≤ k := by simpa using h3
      obtain ⟨s, s', b1, b2, b3⟩ := before hrun (i := i - t.consts.size) (by omega)
      rw [hop] at b3
      simp only [tstep, if_neg (Nat.not_lt.mpr hk), Option.some.injEq] at b3
      have hv := defined b2 b1 (by rw [← b3]; rfl)
      rw [show t.consts.size + (i - t.consts.size) = i by omega, ← hT] at hv
      rw [ok.get hg]
      simp only [Node.val]
      rw [hv]
      have := steps_le _ _ _ b1.run (by simp)
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.le_trans (Nat.mod_le _ _) this
    · cases h3
  · cases h

theorem unitsOk_sound {E : World} {tb : Tab} (ok : Ok E tb) {fin : TSt} (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin)
    (hT : E.T = fin.vals) {guards : List Atom} (hg : ∀ g ∈ guards, g.val E ≠ 0) {τ : XSt} {u : Atom} {limit start : Nat}
    (h : unitsOk t tb guards τ u limit start = true) :
    start ≤ limit ∧ limit < 2 ^ 40 ∧ charge E τ ≤ start ∧ (u.val E).toNat = charge E τ + (limit - start) := by
  unfold unitsOk at h
  split at h
  · cases h
  · rename_i l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    -- what is counted is small
    have hb : charge E τ ≤ chargeBound τ := by
      have a1 : (τ.hops.map fun h => if h.1.val E = 0 then h.2 else 0).sum ≤ (τ.hops.map (·.2)).sum := by
        induction τ.hops with
        | nil => simp
        | cons q hs ih => simp only [List.map_cons, List.sum_cons]; split <;> omega
      have a2 : (τ.calls.map fun c => (c.val E).toNat).sum ≤ τ.calls.length * callLimit := by
        rw [List.all_eq_true] at h2
        generalize τ.calls = cs at h2
        induction cs with
        | nil => simp
        | cons q cs ih =>
          have := isSteps_le ok hrun hT (h2 q (by simp))
          have := ih fun x hx => h2 x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          omega
      unfold charge chargeBound
      omega
    -- the sum is zero
    have hz : (u.val E) = (charge E τ + (limit - start)).toUInt64 := by
      have := Lin.add_val ok 4096 { l with c := l.c + (limit - start).toUInt64 } (0 - 1) u
      have zero : (Lin.add tb 4096 { l with c := l.c + (limit - start).toUInt64 } (0 - 1) u).val E = 0 := by
        generalize Lin.add tb 4096 { l with c := l.c + (limit - start).toUInt64 } (0 - 1) u = z at h1
        unfold Lin.isZero at h1
        simp only [decide_eq_true_eq, List.all_eq_true] at h1
        obtain ⟨z1, z2⟩ := h1
        unfold Lin.val
        rw [z1]
        have : ∀ ts : List (Nat × UInt64), (∀ q ∈ ts, q.2 = 0) → (ts.map fun q => q.2 * E.V q.1).foldr (· + ·) 0 = 0 := by
          intro ts
          induction ts with
          | nil => intro _; rfl
          | cons q ts ih =>
            intro hq
            simp only [List.map_cons, List.foldr_cons, ih fun x hx => hq x (List.mem_cons_of_mem _ hx), hq q (by simp)]
            simp
        rw [this _ z2]
        rfl
      rw [zero] at this
      have hv := chargeLin_val ok hl
      have e : ({ l with c := l.c + (limit - start).toUInt64 } : Lin).val E = l.val E + (limit - start).toUInt64 := by simp only [Lin.val]; grind
      rw [e, hv] at this
      simp only [Nat.toUInt64_eq, UInt64.ofNat_add] at this ⊢
      grind
    have hn : (u.val E).toNat = charge E τ + (limit - start) := by
      rw [hz, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hle : (u.val E).toNat ≤ limit := by
      split at h6
      · exact of_decide_eq_true h6
      · rw [List.any_eq_true] at h6
        obtain ⟨g, hgm, hgg⟩ := h6
        split at hgg
        · rename_i x c hgn
          simp only [decide_eq_true_eq] at hgg
          have := hg g hgm
          rw [ok.get hgn] at this
          simp only [Node.val, BinOp.eval, Atom.val_k] at this
          have hh : x.val E ≤ c := by
            by_cases q : x.val E ≤ c
            · exact q
            · exact absurd (by simp [bit, q]) this
          rw [hgg.1] at hh
          exact Nat.le_trans (UInt64.le_iff_toNat_le.mp hh) hgg.2
        · cases hgg
    exact ⟨h3, h4, by omega, hn⟩

end

end Trjitt.Decompile.FissionCert
