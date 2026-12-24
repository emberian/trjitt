-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeDag
import Trjitt.AxiomGate

/-!
# A path of the graph evaluates

`Values T`: `T` gives every constant and node its value. There is always such a table (`exists_values`). `leaf_run`: when the facts
hold that a path rests on, its tape evaluates, to the values of the table.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- The value of an operation without effect. -/
def opVal (M : Mem) (T : Nat → UInt64) : FissionOp → UInt64
  | .load w a => readM M a w
  | .bin op a b => op.eval (T a) (T b)
  | .un op a => op.eval (T a)
  | .loadx w at' b => readM M (atx at' (T b)) w
  | _ => 0

def total (T : Nat → UInt64) : List Nat → Nat
  | [] => 0
  | a :: l => (total T l + (T a).toNat) % 2 ^ 128

/-- What a call gives. -/
def callVal (Ps : Array Prog) (T : Nat → UInt64) (c : CallSpec) : Option (Nat × UInt64 × Array UInt64) :=
  c.eval Ps (c.regs.map T) (c.ins.map fun q => T q.2.2)

def dataAt (P : Prog) (w : MemWidth) (v : UInt64) : Option UInt64 :=
  let base := if P.p.version = .v3 then 0 else P.roVaddr
  if base ≤ v ∧ (v - base).toNat + w.bytes.toNat ≤ P.ro.size then some (readInput P.ro w (v - base).toNat) else none

def ndVal (Ps : Array Prog) (D : Dag) (M : Mem) (T : Nat → UInt64) : Nd → UInt64
  | .op o => opVal M T o
  | .sumeq A B => bit (total T A == total T B)
  | .call c => match callVal Ps T c with | some r => r.2.1 | none => 0
  | .res k i => match D.nds[i]! with
    | .call c => match callVal Ps T c with
      | some r => if k < c.outs.size then r.2.2.getD k 0 else r.1.toUInt64
      | none => 0
    | _ => 0
  | .ro w a p => match (Ps[p]?).bind fun P => dataAt P w (T a) with | some v => v | none => 0

structure Values (Ps : Array Prog) (D : Dag) (M : Mem) (T : Nat → UInt64) : Prop where
  const : ∀ k, k < D.nc → T k = D.consts.getD k 0
  node  : ∀ i, i < D.nds.size → T (D.nc + i) = ndVal Ps D M T D.nds[i]!

def Fact.Holds (Ps : Array Prog) (D : Dag) (T : Nat → UInt64) : Fact → Prop
  | .cond a pol => (T a != 0) = pol
  | .within a b c => T a - T b ≤ T c
  | .called i => ∃ c r, D.nds[i]! = .call c ∧ callVal Ps T c = some r
  | .inData i => ∃ w a p P v, D.nds[i]! = .ro w a p ∧ Ps[p]? = some P ∧ dataAt P w (T a) = some v

/-! ## The table -/

theorem total_congr {T U : Nat → UInt64} : ∀ {l : List Nat}, (∀ a ∈ l, T a = U a) → total T l = total U l
  | [], _ => rfl
  | a :: l, h => by
    have := total_congr (l := l) fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [total, h a (by simp), this]

theorem callVal_congr {Ps : Array Prog} {T U : Nat → UInt64} {c : CallSpec} (h : ∀ a ∈ (Nd.call c).refs, T a = U a) : callVal Ps T c = callVal Ps U c := by
  simp only [Nd.refs, List.mem_append, List.mem_map] at h
  have e1 : c.regs.map T = c.regs.map U := Array.map_congr_left fun a ha => h a (.inl (by simpa using ha))
  have e2 : (c.ins.map fun q => T q.2.2) = c.ins.map fun q => U q.2.2 := Array.map_congr_left fun q hq => h _ (.inr ⟨q, by simpa using hq, rfl⟩)
  simp only [callVal, e1, e2]

theorem opVal_congr {M : Mem} {T U : Nat → UInt64} {o : FissionOp} (h : ∀ a ∈ o.refs, T a = U a) : opVal M T o = opVal M U o := by
  cases o <;> simp_all [opVal, FissionOp.refs]

section
variable {Ps : Array Prog} {D : Dag} {M : Mem}

theorem Dag.ok_at (h : D.ok = true) {i : Nat} (hi : i < D.nds.size) :
    (∀ a ∈ D.nds[i]!.refs, a < D.nc + i) ∧ (∀ o, D.nds[i]! = .op o → pureOp o = true) ∧ ∀ k j, D.nds[i]! = .res k j → j < i ∧ ∃ c, D.nds[j]! = .call c := by
  unfold Dag.ok at h
  rw [List.all_eq_true] at h
  have h := h i (by simpa using hi)
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun a ha => by simpa using h.1 a ha, fun o ho => ?_, fun k j hj => ?_⟩
  · have := h.2; rw [ho] at this; exact this
  · have := h.2
    rw [hj] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    split at h2
    · rename_i c hc; exact ⟨c, hc⟩
    · cases h2

/-- What node `i` depends on. -/
theorem ndVal_congr (hok : D.ok = true) {i : Nat} (hi : i < D.nds.size) {T U : Nat → UInt64} (h : ∀ a, a < D.nc + i → T a = U a) :
    ndVal Ps D M T D.nds[i]! = ndVal Ps D M U D.nds[i]! := by
  obtain ⟨h1, -, h3⟩ := D.ok_at hok hi
  have h1' : ∀ a ∈ D.nds[i]!.refs, T a = U a := fun a ha => h a (h1 a ha)
  cases hn : D.nds[i]! with
  | op o => rw [hn] at h1'; exact opVal_congr h1'
  | sumeq A B =>
    rw [hn] at h1'
    simp only [Nd.refs, List.mem_append] at h1'
    simp only [ndVal, total_congr fun a ha => h1' a (.inl ha), total_congr fun a ha => h1' a (.inr ha)]
  | call c => rw [hn] at h1'; simp only [ndVal, callVal_congr h1']
  | res k j =>
    obtain ⟨hj, c, hc⟩ := h3 k j hn
    have := (D.ok_at hok (by omega : j < D.nds.size)).1
    rw [hc] at this
    simp only [ndVal, hc, callVal_congr fun a ha => h a (by have := this a ha; omega)]
  | ro w a p =>
    rw [hn] at h1'
    simp only [ndVal, h1' a (by simp [Nd.refs])]

def tableTo (Ps : Array Prog) (D : Dag) (M : Mem) : Nat → Array UInt64
  | 0 => D.consts
  | n + 1 => (tableTo Ps D M n).push (ndVal Ps D M (fun k => (tableTo Ps D M n).getD k 0) D.nds[n]!)

theorem tableTo_size : ∀ n, (tableTo Ps D M n).size = D.nc + n
  | 0 => rfl
  | n + 1 => by rw [tableTo, Array.size_push, tableTo_size n]; omega

theorem tableTo_keep : ∀ {m n : Nat}, n ≤ m → ∀ k, k < D.nc + n → (tableTo Ps D M m).getD k 0 = (tableTo Ps D M n).getD k 0 := by
  intro m
  induction m with
  | zero => intro n h k _; rw [Nat.le_zero.mp h]
  | succ m ih =>
    intro n h k hk
    by_cases e : n = m + 1
    · rw [e]
    · rw [← ih (by omega) k hk, tableTo]
      have : k ≠ (tableTo Ps D M m).size := by rw [tableTo_size]; omega
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, this]

theorem exists_values (hok : D.ok = true) (Ps : Array Prog) (M : Mem) : ∃ T, Values Ps D M T := by
  refine ⟨fun k => (tableTo Ps D M D.nds.size).getD k 0, fun k hk => tableTo_keep (Nat.zero_le _) k (by omega), fun i hi => ?_⟩
  rw [tableTo_keep (n := i + 1) (by omega) _ (by omega), ndVal_congr hok hi (U := fun k => (tableTo Ps D M i).getD k 0) fun a ha => tableTo_keep (by omega) a ha]
  have : D.nc + i = (tableTo Ps D M i).size := (tableTo_size i).symm
  rw [this, tableTo]
  simp [Array.getD_eq_getD_getElem?]

/-! ## The run -/

theorem ref_lt {t : FissionTape} (h : tapeOk t = true) {i a : Nat} (hi : i < t.ops.size) (ha : a ∈ t.ops[i]!.refs) : a < t.consts.size + i := by
  unfold tapeOk at h
  rw [List.all_eq_true] at h
  have := h i (by simpa using hi)
  unfold opOk at this
  rw [Bool.and_eq_true, List.all_eq_true] at this
  simpa using this.1 a ha

/-- The stores of a tape in order, the newest first, and its units. -/
def storesOn (T : Nat → UInt64) : List FissionOp → List (Nat × MemWidth × UInt64)
  | [] => []
  | .store w a at' :: l => storesOn T l ++ [(at', w, T a)]
  | .storex w a b at' :: l => storesOn T l ++ [(atx at' (T b), w, T a)]
  | _ :: l => storesOn T l

def unitsOn (T : Nat → UInt64) : List FissionOp → UInt64 → UInt64
  | [], u => u
  | .out a slot :: l, u => unitsOn T l (if slot = 0 then T a else u)
  | _ :: l, u => unitsOn T l u

/-- The run of the tape stands before the value `k`. -/
structure Stands (Ps : Array Prog) (D : Dag) (T : Nat → UInt64) (t : FissionTape) (num : Num) (k : Nat) (m : Sums) (s : TSt) : Prop where
  size : s.vals.size = k
  vals : ∀ j, j < k → s.vals.getD j 0 = T (at! num j)
  suma : s.acca = total T m.a
  sumb : s.accb = total T m.b
  cur  : ∀ j n, m.cur = some (j, n) → ∃ c c' r, t.calls[j]? = some c ∧ D.nds[n]! = .call c' ∧ c'.outs = c.outs ∧ callVal Ps T c' = some r ∧ s.outs = r.2.2 ∧ s.steps = r.1

variable {T : Nat → UInt64} {t : FissionTape} {num : Num} {fs : List Fact}

theorem isNode_val (hV : Values Ps D M T) {x : Nat} {n : Nd} (h : isNode D x n = true) : T x = ndVal Ps D M T n := by
  simp only [isNode, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, rfl⟩ := h
  rw [← hV.node _ h2, show D.nc + (x - D.nc) = x by omega]

theorem isZero_val (hV : Values Ps D M T) {x : Nat} (h : isZero D x = true) : T x = 0 := by
  simp only [isZero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [hV.const x h.1, ← h.2]
  have : x < D.consts.size := h.1
  simp [Array.getD_eq_getD_getElem?, this]

theorem push_vals {vals : Array UInt64} {k : Nat} (hs : vals.size = k) (hv : ∀ j, j < k → vals.getD j 0 = T (at! num j)) {x : UInt64} (hx : x = T (at! num k)) :
    (vals.push x).size = k + 1 ∧ ∀ j, j < k + 1 → (vals.push x).getD j 0 = T (at! num j) := by
  refine ⟨by simp [hs], fun j hj => ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split
  · rename_i e; rw [e, hs]; simpa using hx
  · have := hv j (by omega); simpa [Array.getD_eq_getD_getElem?] using this

/-- A callee is the same whatever the values are called that go in. -/
theorem replay_renamed (P : Prog) (num : Num) (c : CallSpec) (rv iv : Array UInt64) : replay P (renamed num c) rv iv = replay P c rv iv := by
  have h1 : ∀ iv s va w, rload P (renamed num c) iv s va w = rload P c iv s va w := fun iv s va w => by
    have : ((renamed num c).ins.map fun q => (q.1, q.2.1)) = c.ins.map fun q => (q.1, q.2.1) := by simp only [renamed, Array.map_map]; rfl
    unfold rload
    rw [this]; rfl
  have h2 : ∀ s va w v, rstore P (renamed num c) s va w v = rstore P c s va w v := fun s va w v => rfl
  have h3 : ∀ iv s i, rexec P (renamed num c) iv s i = rexec P c iv s i := fun iv s i => by cases i <;> simp only [rexec, h1, h2]
  have h4 : ∀ iv s, rstep P (renamed num c) iv s = rstep P c iv s := fun iv s => by simp only [rstep, h3]
  have h5 : ∀ iv n k s, rrun P (renamed num c) iv n k s = rrun P c iv n k s := fun iv n => by
    induction n with
    | zero => intro k s; rfl
    | succ n ih => intro k s; simp only [rrun, h4, ih]
  unfold replay
  rw [h5]; rfl

theorem call_renamed {k : Nat} {s : TSt} (hv : ∀ j, j < k → s.vals.getD j 0 = T (at! num j)) {c : CallSpec}
    (hr : ∀ a ∈ c.regs.toList, a < k) (hi : ∀ q ∈ c.ins.toList, q.2.2 < k) :
    c.eval Ps (c.regs.map s.v) (c.ins.map fun q => s.v q.2.2) = callVal Ps T (renamed num c) := by
  have e1 : c.regs.map s.v = (c.regs.map (at! num)).map T := by
    rw [Array.map_map]; exact Array.map_congr_left fun a ha => hv a (hr a (by simpa using ha))
  have e2 : (c.ins.map fun q => s.v q.2.2) = (c.ins.map fun q => (q.1, q.2.1, at! num q.2.2)).map fun q => T q.2.2 := by
    rw [Array.map_map]; exact Array.map_congr_left fun q hq => hv _ (hi q (by simpa using hq))
  rw [e1, e2]
  simp only [callVal, CallSpec.eval, replay_renamed]
  rfl

/-- One operation. -/
theorem emb_step (hV : Values Ps D M T) (hf : ∀ f ∈ fs, f.Holds Ps D T) {i : Nat} (hi : i < t.ops.size) (hok : tapeOk t = true) {m m' : Sums} {s : TSt}
    (h : Stands Ps D T t num (t.consts.size + i) m s) (he : embOp D t num fs (t.consts.size + i) m t.ops[i]! = some m') :
    ∃ s', tstep Ps t M s t.ops[i]! = some s' ∧ Stands Ps D T t num (t.consts.size + i + 1) m' s' ∧
      s'.stores = storesOn (T ∘ at! num) [t.ops[i]!] ++ s.stores ∧ s'.units = unitsOn (T ∘ at! num) [t.ops[i]!] s.units := by
  have ref : ∀ a ∈ t.ops[i]!.refs, s.v a = T (at! num a) := fun a ha => h.vals a (ref_lt hok hi ha)
  have hcall : ∀ j c, t.ops[i]! = .call j → t.calls[j]? = some c → (∀ a ∈ c.regs.toList, a < t.consts.size + i) ∧ ∀ q ∈ c.ins.toList, q.2.2 < t.consts.size + i := by
    intro j c e1 e2
    unfold tapeOk at hok
    rw [List.all_eq_true] at hok
    have := hok i (by simpa using hi)
    unfold opOk at this
    rw [e1] at this
    simp only [e2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact ⟨fun a ha => this.2.1.1.2 a ha, fun q hq => this.2.1.2 q hq⟩
  have mem : ∀ {f}, fs.contains f = true → f.Holds Ps D T := fun hc => hf _ (by simpa using hc)
  -- a value more, the rest as it was
  have more : ∀ {x : UInt64}, x = T (at! num (t.consts.size + i)) → Stands Ps D T t num (t.consts.size + i + 1) m (s.push x) := fun hx =>
    have p := push_vals h.size h.vals hx
    ⟨p.1, p.2, h.suma, h.sumb, h.cur⟩
  revert ref he hcall
  cases t.ops[i]! with
  | nop =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    exact ⟨_, rfl, more (isZero_val hV h1).symm, rfl, rfl⟩
  | load w a =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    exact ⟨_, rfl, more (isNode_val hV h1).symm, rfl, rfl⟩
  | bin op a b =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    refine ⟨_, rfl, more ?_, rfl, rfl⟩
    rw [isNode_val hV h1, ref a (by simp [FissionOp.refs]), ref b (by simp [FissionOp.refs])]; rfl
  | un op a =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    refine ⟨_, rfl, more ?_, rfl, rfl⟩
    rw [isNode_val hV h1, ref a (by simp [FissionOp.refs])]; rfl
  | loadx w at' b =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    refine ⟨_, rfl, more ?_, rfl, rfl⟩
    rw [isNode_val hV h1, ref b (by simp [FissionOp.refs])]; rfl
  | range a b c =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨⟨h1, h2⟩, rfl⟩ := he
    have g : s.v a - s.v b ≤ s.v c := by
      rw [ref a (by simp [FissionOp.refs]), ref b (by simp [FissionOp.refs]), ref c (by simp [FissionOp.refs])]; exact mem h2
    exact ⟨s.push (s.v a), by simp only [tstep, ite_eq_left g], more (by rw [h1, ref a (by simp [FissionOp.refs])]), rfl, rfl⟩
  | guard a pol =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨⟨h1, h2⟩, rfl⟩ := he
    have g : (s.v a != 0) = pol := by rw [ref a (by simp [FissionOp.refs])]; exact mem h2
    exact ⟨s.push 0, by simp only [tstep, ite_eq_left g], more (isZero_val hV h1).symm, rfl, rfl⟩
  | call j =>
    intro he ref hc
    simp only [embOp] at he
    split at he
    · rename_i c hcj
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at he
      obtain ⟨⟨h1, h2⟩, rfl⟩ := he
      obtain ⟨c', r, g1, g2⟩ := mem h2
      have hx := isNode_val hV h1
      simp only [isNode, Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [h1.2] at g1
      cases g1
      obtain ⟨q1, q2⟩ := hc j c rfl hcj
      have ev := call_renamed (Ps := Ps) (s := s) h.vals q1 q2
      rw [g2] at ev
      refine ⟨{ s.push r.2.1 with outs := r.2.2, steps := r.1 }, by simp only [tstep, hcj, ev], ?_, rfl, rfl⟩
      have p := push_vals h.size h.vals (x := r.2.1) (by rw [hx]; simp only [ndVal, g2])
      refine ⟨p.1, p.2, h.suma, h.sumb, fun j' n' e => ?_⟩
      cases e
      exact ⟨c, _, r, hcj, h1.2, rfl, g2, rfl, rfl⟩
    · cases he
  | callout q j =>
    intro he ref _
    simp only [embOp] at he
    split at he
    · rename_i j' n hcur
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at he
      obtain ⟨⟨rfl, h2⟩, rfl⟩ := he
      obtain ⟨c, c', r, g1, g2, g3, g4, g5, g6⟩ := h.cur _ _ hcur
      refine ⟨_, rfl, more ?_, rfl, rfl⟩
      rw [isNode_val hV h2]
      simp only [ndVal, g2, g4, g3, g5, g6]
      have : t.calls.getD j default = c := by simp [Array.getD_eq_getD_getElem?, g1]
      rw [this]
    · cases he
  | accz =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    have p := push_vals h.size h.vals (isZero_val hV h1).symm
    exact ⟨_, rfl, ⟨p.1, p.2, rfl, rfl, h.cur⟩, rfl, rfl⟩
  | acca a =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    have p := push_vals h.size h.vals (isZero_val hV h1).symm
    exact ⟨_, rfl, ⟨p.1, p.2, by simp only [total, h.suma, ref a (by simp [FissionOp.refs])], h.sumb, h.cur⟩, rfl, rfl⟩
  | accb a =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    have p := push_vals h.size h.vals (isZero_val hV h1).symm
    exact ⟨_, rfl, ⟨p.1, p.2, h.suma, by simp only [total, h.sumb, ref a (by simp [FissionOp.refs])], h.cur⟩, rfl, rfl⟩
  | acceq =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    refine ⟨_, rfl, more ?_, rfl, rfl⟩
    rw [isNode_val hV h1, h.suma, h.sumb]; rfl
  | roload w a p =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨⟨h1, h2⟩, rfl⟩ := he
    obtain ⟨w', a', p', P, v, g1, g2, g3⟩ := mem h2
    have hx := isNode_val hV h1
    simp only [isNode, Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [h1.2] at g1
    cases g1
    refine ⟨s.push v, ?_, more (by rw [hx]; simp only [ndVal, g2, Option.bind_some, g3]), rfl, rfl⟩
    have e : tstep Ps t M s (.roload w a p) = (dataAt P w (s.v a)).map s.push := by
      simp only [tstep, g2, dataAt]
      generalize (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = b
      split <;> rfl
    rw [e, ref a (by simp [FissionOp.refs]), g3]; rfl
  | store w a at' =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    have p := push_vals h.size h.vals (isZero_val hV h1).symm
    exact ⟨_, rfl, ⟨p.1, p.2, h.suma, h.sumb, h.cur⟩, by simp [storesOn, ref a (by simp [FissionOp.refs])], rfl⟩
  | storex w a b at' =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    have p := push_vals h.size h.vals (isZero_val hV h1).symm
    exact ⟨_, rfl, ⟨p.1, p.2, h.suma, h.sumb, h.cur⟩, by simp [storesOn, ref a (by simp [FissionOp.refs]), ref b (by simp [FissionOp.refs])], rfl⟩
  | out a slot =>
    intro he ref _
    simp only [embOp, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    have p := push_vals h.size h.vals (isZero_val hV h1).symm
    exact ⟨_, rfl, ⟨p.1, p.2, h.suma, h.sumb, h.cur⟩, rfl, by simp [unitsOn, ref a (by simp [FissionOp.refs])]⟩

theorem storesOn_cons (U : Nat → UInt64) (o : FissionOp) (l : List FissionOp) : storesOn U (o :: l) = storesOn U l ++ storesOn U [o] := by
  cases o <;> simp [storesOn]

theorem unitsOn_cons (U : Nat → UInt64) (o : FissionOp) (l : List FissionOp) (u : UInt64) : unitsOn U (o :: l) u = unitsOn U l (unitsOn U [o] u) := by
  cases o <;> simp [unitsOn]

/-- **When the facts hold that a path rests on, its tape evaluates**, to the values, stores and units of the table. -/
theorem leaf_run (hV : Values Ps D M T) (hf : ∀ f ∈ fs, f.Holds Ps D T) (h : leafOk D t num fs = true) :
    ∃ fin, trun Ps t M t.ops.toList { vals := t.consts } = some fin ∧ (∀ k, k < t.consts.size + t.ops.size → fin.vals.getD k 0 = T (at! num k)) ∧
      fin.stores = storesOn (T ∘ at! num) t.ops.toList ∧ fin.units = unitsOn (T ∘ at! num) t.ops.toList 0 := by
  simp only [leafOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hok, hc⟩, he⟩ := h
  have key : ∀ (n i : Nat) (m : Sums) (s : TSt), i + n = t.ops.size → Stands Ps D T t num (t.consts.size + i) m s →
      emb D t num fs (t.ops.toList.drop i) (t.consts.size + i) m = true →
      ∃ fin m', trun Ps t M (t.ops.toList.drop i) s = some fin ∧ Stands Ps D T t num (t.consts.size + t.ops.size) m' fin ∧
        fin.stores = storesOn (T ∘ at! num) (t.ops.toList.drop i) ++ s.stores ∧ fin.units = unitsOn (T ∘ at! num) (t.ops.toList.drop i) s.units := by
    intro n
    induction n with
    | zero =>
      intro i m s hi h _
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      exact ⟨s, m, rfl, by rw [← hi]; exact h, rfl, rfl⟩
    | succ n ih =>
      intro i m s hi h he
      have hi' : i < t.ops.size := by omega
      have e : t.ops.toList.drop i = t.ops[i]! :: t.ops.toList.drop (i + 1) := by
        rw [getElem!_pos t.ops i hi', List.drop_eq_getElem_cons (by simpa using hi')]
        simp
      rw [e, emb] at he
      split at he
      · rename_i m1 h1
        obtain ⟨s1, g1, g2, g3, g4⟩ := emb_step hV hf hi' hok h h1
        obtain ⟨fin, m2, q1, q2, q3, q4⟩ := ih (i + 1) m1 s1 (by omega) g2 he
        refine ⟨fin, m2, ?_, q2, ?_, ?_⟩
        · rw [e, trun, g1]; exact q1
        · rw [e, storesOn_cons, q3, g3, List.append_assoc]
        · rw [e, unitsOn_cons, q4, g4]
      · cases he
  obtain ⟨fin, m, q1, q2, q3, q4⟩ := key t.ops.size 0 { a := [], b := [], cur := none } { vals := t.consts } (by omega)
    ⟨rfl, fun j hj => by rw [hV.const _ (hc j hj).1, (hc j hj).2], rfl, rfl, fun _ _ e => by cases e⟩ (by simpa using he)
  exact ⟨fin, by simpa using q1, q2.vals, by simpa using q3, by simpa using q4⟩

end

#trjitt_verify_axioms leaf_run

end Trjitt.Decompile.TapeCode
