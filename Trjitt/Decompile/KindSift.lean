-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindTrim

/-!
# Questions whose answers are known

A graph asks what the program asked, in the program's order: is this byte at most 5, is it at most 7, is it 8, ... is it 25? `sift` goes through a tree from its top and

* asks first for the one value that a variable must have in the end (`pin`), and writes that value wherever the variable was;
* leaves out questions that are answered by what was asked before (`Facts`), and operations on constants or that were done before.

What `pin` proposes nobody has to trust: one more question can only make one more miss. `sift_answers`: **the answers that are left are the graph's**.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- What is known on the way through a tree, in its new variables. -/
structure Facts where
  /-- Bounds; nothing else of the state is used. -/
  σ : KSt
  /-- Operations that were done, and what they gave. -/
  done : List (Bool × Bool × AluOp × Vl × Vl × Vl) := []

/-- Nothing is known. -/
def KSt.blankSlate : KSt := { pc := 0, regs := #[], frames := [], units := .none, cells := [], stale := [], bnds := [], zero := [], n := 0 }

/-- The answer to a question, if the ranges of its operands give one. -/
def KSt.answer (σ : KSt) (w32 : Bool) (c : JmpCond) (a b : Vl) : Option Bool :=
  match a, b with
  | .k x, .k y => some (jccV w32 c x y)
  | a, b =>
    if w32 then .none else
    if a = b ∧ (c = .eq ∨ c = .ge ∨ c = .le) then some true else if a = b ∧ (c = .ne ∨ c = .gt ∨ c = .lt) then some false else
    match σ.span a, σ.span b with
    | some (l, h), some (l', h') => match c with
      | .gt => if h' < l then some true else if h ≤ l' then some false else .none
      | .ge => if h' ≤ l then some true else if h < l' then some false else .none
      | .lt => if h < l' then some true else if h' ≤ l then some false else .none
      | .le => if h ≤ l' then some true else if h' < l then some false else .none
      | .eq => if h < l' ∨ h' < l then some false else .none
      | .ne => if h < l' ∨ h' < l then some true else .none
      | _ => .none
    | _, _ => .none

/-- The value that variable `i` must have wherever the tree does not miss, as far as `n` steps show. Advice. -/
def GTree.pin (i : Nat) : Nat → GTree → Option UInt64
  | 0, _ => .none
  | n + 1, t => match t with
    | .op _ k => k.pin i n
    | .br false .ne (.v j c) (.k y) .miss k => if j = i then some (y - c) else k.pin i n
    | .br false .eq (.v j c) (.k y) k .miss => if j = i then some (y - c) else k.pin i n
    | .br _ _ _ _ .miss k => k.pin i n
    | .br _ _ _ _ k .miss => k.pin i n
    | _ => .none

/-- A question about a variable that has to have one value: which one, if a miss is one of the answers here. -/
def GTree.wants (t : GTree) : Option (Nat × UInt64) := match t with
  | .br _ _ a b y n =>
    let miss := match y, n with | .miss, _ => true | _, .miss => true | _, _ => false
    if !miss then .none else
    let ask (x : Vl) : Option (Nat × UInt64) := match x with | .v i _ => (t.pin i 60).map (i, ·) | .k _ => .none
    (ask a).orElse fun _ => ask b
  | _ => .none

def Facts.push (K : Facts) : Facts := { K with σ := { K.σ with n := K.σ.n + 1 } }

/-- The new variable `i` is worth `z`. -/
def Facts.learn (K : Facts) (i : Nat) (z : UInt64) : Facts := { σ := K.σ.learn i z, done := K.done.map fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.1.put i z, q.2.2.2.2.1.put i z, q.2.2.2.2.2.put i z) }

def Ren.learn (ν : Ren) (i : Nat) (z : UInt64) : Ren := ν.map (·.map (.put i z))

/-- One tree. `size j`: how many parameters node `j` has; `n`: new variables so far. -/
def GTree.sift (ver : Version) (size : Nat → Nat) : Nat → GTree → Nat → Ren → Facts → GTree
  | 0, _, _, _, _ => .miss
  | f + 1, t, n, ν, K =>
    match t.wants.bind fun q => match ν.getD q.1 .none with
      | some (.v i c) => some (i, q.2 - c)
      | _ => .none with
    | some (i, z) => .br false .ne (.v i 0) (.k z) .miss (t.sift ver size f n (ν.learn i z) (K.learn i z))
    | .none => match t with
      | .op (.alu w32 imm o a b) k => match ν.vl a, ν.vl b with
        | some a, some b => match fold ver w32 imm o a b with
          | some x => k.sift ver size f n (ν.push (some x)) K
          | .none => match K.done.find? fun q => q.1 = w32 && q.2.1 = imm && q.2.2.1 = o && q.2.2.2.1 = a && q.2.2.2.2.1 = b with
            | some q => k.sift ver size f n (ν.push (some q.2.2.2.2.2)) K
            | .none =>
              let σ := if w32 && ver.explicitSignExt then { K.σ with n := K.σ.n + 1 } else K.σ.gain w32 o a b
              .op (.alu w32 imm o a b) (k.sift ver size f (n + 1) (ν.push (some (.v n 0))) { σ, done := (w32, imm, o, a, b, .v n 0) :: K.done })
        | _, _ => .miss
      | .op (.endian e a) k => match ν.vl a with
        | some (.k c) => k.sift ver size f n (ν.push (some (.k (evalEndian e c)))) K
        | some a => .op (.endian e a) (k.sift ver size f (n + 1) (ν.push (some (.v n 0))) K.push)
        | .none => .miss
      | .op (.load w a) k => match ν.vl a with
        | some a => .op (.load w a) (k.sift ver size f (n + 1) (ν.push (some (.v n 0))) { K with σ := ({ K.σ with n := K.σ.n + 1 }).bound (.v n 0) 0 (top w) })
        | .none => .miss
      | .op (.store w a x) k => match ν.vl a, ν.vl x with
        | some a, some x => .op (.store w a x) (k.sift ver size f n ν K)
        | _, _ => .miss
      | .br w32 c a b y m => match ν.vl a, ν.vl b with
        | some a, some b => match K.σ.answer w32 c a b with
          | some true => y.sift ver size f n ν K
          | some false => m.sift ver size f n ν K
          | .none => .br w32 c a b (y.sift ver size f n ν { K with σ := K.σ.side w32 c a b true }) (m.sift ver size f n ν { K with σ := K.σ.side w32 c a b false })
        | _, _ => .miss
      | .jump j args => match ν.all args.toList with
        | some l => if l.length = size j then .jump j l.toArray else .miss
        | .none => .miss
      | .done r u => match ν.vl r, ν.vl u with
        | some r, some u => .done r u
        | _, _ => .miss
      | .call h regs u j args => match ν.all regs.toList, ν.vl u, Ren.all ((ν.push (some (.v n 0))).push (some (.v (n + 1) 0))) args.toList with
        | some regs, some u, some l => if l.length = size j then .call h regs.toArray u j l.toArray else .miss
        | _, _, _ => .miss
      | .miss => .miss

/-- Parameters as they are. -/
def sameRen (n : Nat) : Ren := Array.ofFn (n := n) fun i => some (.v i.1 0)

def Graph.sift (ver : Version) (size : Nat → Nat) (G : Graph) : Graph :=
  let size := fun j => if j = 0 then 2 else size j
  ⟨G.nodes.mapIdx fun j t => t.sift ver size (4 * t.size + 4) (size j) (sameRen (size j)) { σ := { KSt.blankSlate with n := size j } }⟩

/-! ## Why -/

/-- What is known holds. -/
structure Holds (ver : Version) (K : Facts) (ρ : Vals) : Prop where
  n : K.σ.n = ρ.size
  bnds : ∀ b ∈ K.σ.bnds, BndIs ρ b
  done : ∀ q ∈ K.done, (q.2.2.2.1.ok ρ.size = true ∧ q.2.2.2.2.1.ok ρ.size = true ∧ q.2.2.2.2.2.ok ρ.size = true) ∧
    aluV ver q.1 q.2.1 q.2.2.1 (q.2.2.2.1.ev ρ) (q.2.2.2.2.1.ev ρ) = some (q.2.2.2.2.2.ev ρ)

section
variable {ver : Version} {size : Nat → Nat} {K : Facts} {ρ ρ' : Vals} {ν : Ren}

theorem bnds_push {σ : KSt} (h : ∀ b ∈ σ.bnds, BndIs ρ b) (z : UInt64) : ∀ b ∈ σ.bnds, BndIs (ρ.push z) b := fun b hb => (h b hb).push z

theorem bnds_gain {σ : KSt} (h : ∀ b ∈ σ.bnds, BndIs ρ b) (hn : σ.n = ρ.size) {w32 imm : Bool} {op : AluOp} {a b : Vl} (hx : w32 = false ∨ ver.explicitSignExt = false) {z : UInt64}
    (hz : aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = some z) : ∀ b' ∈ (σ.gain w32 op a b).bnds, BndIs (ρ.push z) b' := by
  unfold KSt.gain
  split
  · rename_i l u hr
    split
    rotate_left
    · exact bnds_push h z
    rename_i hu
    obtain ⟨g1, g2⟩ := reach_sound h hx hz hr
    have e : (Vl.v σ.n 0).ev (ρ.push z) = z := by rw [hn]; exact Vl.ev_new ρ z
    have := z.toNat_lt
    refine bnds_bound (σ := { σ with n := σ.n + 1 }) (bnds_push h z) (by simp [Vl.ok, hn]) ?_ ?_
    · rw [e, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]; exact g1
    · rw [e, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hu]; exact g2
  · exact bnds_push h z

theorem bnds_learn {σ : KSt} (h : ∀ b ∈ σ.bnds, BndIs ρ b) {i : Nat} {z : UInt64} (hz : ρ.getD i 0 = z) : ∀ b ∈ (σ.learn i z).bnds, BndIs ρ b := by
  intro b hb
  simp only [KSt.learn, List.mem_map] at hb
  obtain ⟨d, hd, rfl⟩ := hb
  have := h d hd
  exact ⟨Vl.ok_put this.a, by rw [Vl.ev_put hz]; exact this.lo, by rw [Vl.ev_put hz]; exact this.hi⟩

theorem bnds_side {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {w32 : Bool} {c : JmpCond} {x y : Vl} {yes : Bool} (hx : x.ok ρ.size = true) (hy : y.ok ρ.size = true)
    (h : jccV w32 c (x.ev ρ) (y.ev ρ) = yes) : ∀ b ∈ (σ.side w32 c x y yes).bnds, BndIs ρ b := by
  have eq : ∀ {x y : Vl}, x.ev ρ = y.ev ρ → ∀ b ∈ (σ.equal x y).bnds, BndIs ρ b := by
    intro x y h
    unfold KSt.equal
    split
    · refine bnds_learn hb ?_
      simp only [Vl.ev] at h
      rw [← h, UInt64.add_sub_cancel]
    · exact hb
  unfold KSt.side
  split
  · exact hb
  rename_i h32
  have h32 : w32 = false := by simpa using h32
  subst h32
  split <;> simp only [jccV, Bool.false_eq_true, ↓reduceIte, evalJcc64, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_eq_false_iff_eq] at h
  · exact eq h
  · exact eq h
  · exact bnds_under hb hx hy (UInt64.le_iff_toNat_le.mp h)
  · exact bnds_under hb hx hy (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h))
  · exact bnds_under hb hy hx (UInt64.le_iff_toNat_le.mp h)
  · exact bnds_under hb hy hx (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h))
  · exact bnds_under hb hx hy (UInt64.lt_iff_toNat_lt.mp h)
  · exact bnds_under hb hx hy (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h))
  · exact bnds_under hb hy hx (UInt64.lt_iff_toNat_lt.mp h)
  · exact bnds_under hb hy hx (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h))
  · split
    · exact bnds_signed hb hx h
    · exact hb
  · split
    · exact bnds_signed hb hx (Int64.not_lt.mp h)
    · exact hb
  · split
    · exact bnds_signed hb hx (Int64.le_of_lt h)
    · exact hb
  · split
    · exact bnds_signed hb hx (Int64.le_of_lt (Int64.not_le.mp h))
    · exact hb
  · exact hb

/-- **A question that is not asked** had this answer. -/
theorem answer_sound {σ : KSt} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {w32 : Bool} {c : JmpCond} {a b : Vl} {r : Bool} (h : σ.answer w32 c a b = some r) : jccV w32 c (a.ev ρ) (b.ev ρ) = r := by
  unfold KSt.answer at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  rename_i h32
  have h32 : w32 = false := by simpa using h32
  subst h32
  split at h
  · rename_i hc; obtain ⟨rfl, rfl | rfl | rfl⟩ := hc <;> cases h <;> simp [jccV, evalJcc64]
  split at h
  · rename_i hc; obtain ⟨rfl, rfl | rfl | rfl⟩ := hc <;> cases h <;> simp [jccV, evalJcc64]
  split at h
  · rename_i l u l' u' h1 h2
    have g1 := span_sound hb h1; have g2 := span_sound hb h2
    split at h <;> first
      | (split at h
         · cases h
           simp only [jccV, evalJcc64, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_eq_false_iff_ne, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, gt_iff_lt, ge_iff_le]
           omega
         · split at h
           · cases h
             simp only [jccV, evalJcc64, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, gt_iff_lt, ge_iff_le]
             omega
           · cases h)
      | (split at h
         · cases h
           simp only [jccV, evalJcc64, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne, bne_iff_ne, ne_eq, ← UInt64.toNat_inj]
           omega
         · cases h)
      | cases h
  · cases h

theorem Holds.learn (h : Holds ver K ρ) {i : Nat} {z : UInt64} (hz : ρ.getD i 0 = z) : Holds ver (K.learn i z) ρ where
  n := h.n
  bnds := bnds_learn h.bnds hz
  done := by
    intro q hq
    simp only [Facts.learn, List.mem_map] at hq
    obtain ⟨d, hd, rfl⟩ := hq
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h.done d hd
    exact ⟨⟨Vl.ok_put h1, Vl.ok_put h2, Vl.ok_put h3⟩, by rw [Vl.ev_put hz, Vl.ev_put hz, Vl.ev_put hz]; exact h4⟩

theorem Holds.done_push (h : Holds ver K ρ) (z : UInt64) : ∀ q ∈ K.done, (q.2.2.2.1.ok (ρ.push z).size = true ∧ q.2.2.2.2.1.ok (ρ.push z).size = true ∧ q.2.2.2.2.2.ok (ρ.push z).size = true) ∧
    aluV ver q.1 q.2.1 q.2.2.1 (q.2.2.2.1.ev (ρ.push z)) (q.2.2.2.2.1.ev (ρ.push z)) = some (q.2.2.2.2.2.ev (ρ.push z)) := by
  intro q hq
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h.done q hq
  exact ⟨⟨Vl.ok_mono h1 (by simp), Vl.ok_mono h2 (by simp), Vl.ok_mono h3 (by simp)⟩, by rw [Vl.ev_push h1, Vl.ev_push h2, Vl.ev_push h3]; exact h4⟩

theorem Holds.push (h : Holds ver K ρ) (z : UInt64) : Holds ver K.push (ρ.push z) where
  n := by simp [Facts.push, h.n]
  bnds := bnds_push h.bnds z
  done := h.done_push z

theorem Holds.side (h : Holds ver K ρ) {w32 : Bool} {c : JmpCond} {x y : Vl} {yes : Bool} (hx : x.ok ρ.size = true) (hy : y.ok ρ.size = true)
    (e : jccV w32 c (x.ev ρ) (y.ev ρ) = yes) : Holds ver { K with σ := K.σ.side w32 c x y yes } ρ where
  n := by rw [← h.n]; exact side_n ..
  bnds := bnds_side h.bnds hx hy e
  done := h.done

theorem RenIs.learn (h : RenIs ν ρ ρ') {i : Nat} {z : UInt64} (hz : ρ'.getD i 0 = z) : RenIs (ν.learn i z) ρ ρ' where
  size := by simp [Ren.learn, h.size]
  is := by
    intro j x e
    have e : (ν.getD j none).map (.put i z) = some x := by
      rw [← e]; simp only [Ren.learn, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases ν[j]? <;> rfl
    rw [Option.map_eq_some_iff] at e
    obtain ⟨y, hy, rfl⟩ := e
    obtain ⟨h1, h2⟩ := h.is j y hy
    exact ⟨Vl.ok_put h1, by rw [Vl.ev_put hz, h2]⟩

/-- A value that is there already. -/
theorem RenIs.known (h : RenIs ν ρ ρ') {x : Vl} {z : UInt64} (h1 : x.ok ρ'.size = true) (h2 : x.ev ρ' = z) : RenIs (ν.push (some x)) (ρ.push z) ρ' where
  size := by simp [h.size]
  is := by
    intro i y e
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at e ⊢
    split at e
    · rename_i hi
      cases e
      rw [ite_eq_left (by rw [← h.size]; exact hi)]
      exact ⟨h1, h2⟩
    · rename_i hi
      rw [ite_eq_right (by rw [← h.size]; exact hi)]
      simpa [Array.getD_eq_getD_getElem?] using h.is i y (by simpa [Array.getD_eq_getD_getElem?] using e)

/-- The same end. -/
inductive Alike (size : Nat → Nat) : Res → Res → Prop
  | jump {j ρ m} : ρ.size = size j → Alike size (.jump j ρ m) (.jump j ρ m)
  | done {r u m} : Alike size (.done r u m) (.done r u m)
  | call {h regs u j args args' ρ ρ' m} : args.size = size j → (∀ y z, args.map (·.ev ((ρ.push y).push z)) = args'.map (·.ev ((ρ'.push y).push z))) →
      Alike size (.call h regs u j args ρ m) (.call h regs u j args' ρ' m)

theorem all_length : ∀ {l l' : List Vl}, ν.all l = some l' → l'.length = l.length
  | [], l', e => by cases e; rfl
  | x :: l, l', e => by
    simp only [Ren.all, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, hy, ys, hys, rfl⟩ := e
    simp [all_length (l := l) hys]

theorem all_array (h : RenIs ν ρ ρ') {args : Array Vl} {l : List Vl} (e : ν.all args.toList = some l) : l.toArray.map (·.ev ρ') = args.map (·.ev ρ) ∧ args.size = l.length := by
  refine ⟨?_, by rw [all_length e]; simp⟩
  rw [List.map_toArray, h.all e, ← Array.toList_map, Array.toArray_toList]

theorem sift_tree : ∀ (f : Nat) (t : GTree) (n : Nat) (ν : Ren) (K : Facts) (ρ ρ' : Vals) (m : GuestMem) (res' : Res), RenIs ν ρ ρ' → Holds ver K ρ' → n = ρ'.size →
    gtree ver (t.sift ver size f n ν K) ρ' m = some res' → ∃ res, gtree ver t ρ m = some res ∧ Alike size res res' := by
  intro f
  induction f with
  | zero => intro t n ν K ρ ρ' m res' _ _ _ e; cases e
  | succ f ih =>
    intro t n ν K ρ ρ' m res' h hK hn e
    unfold GTree.sift at e
    split at e
    · -- first the one value
      rename_i i z _
      simp only [gtree] at e
      split at e
      · cases e
      · rename_i hj
        have hz : ρ'.getD i 0 = z := by simpa [jccV, evalJcc64, Vl.ev] using hj
        exact ih t n _ _ ρ ρ' m res' (h.learn hz) (hK.learn hz) hn e
    split at e
    · -- arithmetic
      rename_i w32 imm op a b k _
      split at e
      · rename_i a' b' ha hb
        have oa := h.vl ha; have ob := h.vl hb
        split at e
        · rename_i x hx
          obtain ⟨g1, g2⟩ := fold_sound ρ' hx oa.1 ob.1
          rw [oa.2, ob.2] at g2
          obtain ⟨res, r1, r2⟩ := ih k n _ K (ρ.push (x.ev ρ')) ρ' m res' (h.known g1 rfl) hK hn e
          exact ⟨res, by simp only [gtree, gop, g2, Option.map_some, Option.bind_some]; exact r1, r2⟩
        split at e
        · rename_i q hq
          have hm := List.mem_of_find?_eq_some hq
          have hp := List.find?_some hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
          obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hp
          obtain ⟨⟨-, -, g1⟩, g2⟩ := hK.done q hm
          rw [p1, p2, p3, p4, p5, oa.2, ob.2] at g2
          obtain ⟨res, r1, r2⟩ := ih k n _ K (ρ.push (q.2.2.2.2.2.ev ρ')) ρ' m res' (h.known g1 rfl) hK hn e
          exact ⟨res, by simp only [gtree, gop, g2, Option.map_some, Option.bind_some]; exact r1, r2⟩
        · simp only [gtree, gop, oa.2, ob.2, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
          obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := e
          have hz' : aluV ver w32 imm op (a'.ev ρ') (b'.ev ρ') = some z := by rw [oa.2, ob.2]; exact hz
          have hK' : Holds ver { σ := if (w32 && ver.explicitSignExt) = true then { K.σ with n := K.σ.n + 1 } else K.σ.gain w32 op a' b', done := (w32, imm, op, a', b', .v n 0) :: K.done } (ρ'.push z) := by
            refine ⟨?_, ?_, ?_⟩
            · dsimp only
              split
              · simp [hK.n]
              · rw [(gain_same ..).1]; simp [hK.n]
            · dsimp only
              split
              · exact bnds_push hK.bnds z
              · rename_i hc
                refine bnds_gain hK.bnds hK.n ?_ hz'
                cases w32 <;> simp_all
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · refine ⟨⟨Vl.ok_mono oa.1 (by simp), Vl.ok_mono ob.1 (by simp), by simp [Vl.ok, hn]⟩, ?_⟩
                dsimp only
                rw [Vl.ev_push oa.1, Vl.ev_push ob.1, hn, Vl.ev_new]; exact hz'
              · exact hK.done_push z q hq
          obtain ⟨res, r1, r2⟩ := ih k (n + 1) _ _ (ρ.push z) (ρ'.push z) m res' (h.push z hn) hK' (by simp [hn]) e
          exact ⟨res, ⟨_, ⟨z, hz, rfl⟩, r1⟩, r2⟩
      · cases e
    · -- bytes the other way round
      rename_i en a k _
      split at e
      · rename_i c ha
        have oa := h.vl ha
        obtain ⟨res, r1, r2⟩ := ih k n _ K (ρ.push (evalEndian en c)) ρ' m res' (h.known rfl rfl) hK hn e
        exact ⟨res, by simp only [gtree, gop, Option.bind_some, ← oa.2]; exact r1, r2⟩
      · rename_i a' _ ha
        have oa := h.vl ha
        simp only [gtree, gop, oa.2, Option.bind_some] at e ⊢
        exact ih k (n + 1) _ _ _ _ m res' (h.push _ hn) (hK.push _) (by simp [hn]) e
      · cases e
    · -- a load
      rename_i w a k _
      split at e
      · rename_i a' ha
        have oa := h.vl ha
        simp only [gtree, gop, oa.2, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
        obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := e
        have hK' : Holds ver { K with σ := ({ K.σ with n := K.σ.n + 1 }).bound (.v n 0) 0 (top w) } (ρ'.push z) := by
          refine ⟨?_, ?_, hK.done_push z⟩
          · rw [(bound_same ..).1]; simp [hK.n]
          · refine bnds_bound (σ := { K.σ with n := K.σ.n + 1 }) (bnds_push hK.bnds z) (by simp [Vl.ok, hn]) (u64_lo _) ?_
            rw [hn, Vl.ev_new]; exact load_le hz
        obtain ⟨res, r1, r2⟩ := ih k (n + 1) _ _ (ρ.push z) (ρ'.push z) m res' (h.push z hn) hK' (by simp [hn]) e
        exact ⟨res, ⟨_, ⟨z, hz, rfl⟩, r1⟩, r2⟩
      · cases e
    · -- a store
      rename_i w a x k _
      split at e
      · rename_i a' x' ha hx
        simp only [gtree, gop, (h.vl ha).2, (h.vl hx).2, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
        obtain ⟨_, ⟨m', hm, rfl⟩, e⟩ := e
        obtain ⟨res, r1, r2⟩ := ih k n ν K ρ ρ' m' res' h hK hn e
        exact ⟨res, ⟨_, ⟨m', hm, rfl⟩, r1⟩, r2⟩
      · cases e
    · -- a question
      rename_i w32 c a b y k _
      split at e
      · rename_i a' b' ha hb
        have oa := h.vl ha; have ob := h.vl hb
        split at e
        · rename_i hq
          have hq := answer_sound hK.bnds hq
          rw [oa.2, ob.2] at hq
          simp only [gtree, hq, ↓reduceIte]
          exact ih y n ν K ρ ρ' m res' h hK hn e
        · rename_i hq
          have hq := answer_sound hK.bnds hq
          rw [oa.2, ob.2] at hq
          simp only [gtree, hq, Bool.false_eq_true, ↓reduceIte]
          exact ih k n ν K ρ ρ' m res' h hK hn e
        · simp only [gtree] at e ⊢
          split at e
          · rename_i hj
            have hK' := hK.side oa.1 ob.1 hj
            rw [oa.2, ob.2] at hj
            rw [ite_eq_left hj]
            exact ih y n ν _ ρ ρ' m res' h hK' hn e
          · rename_i hj
            have hK' := hK.side (yes := false) oa.1 ob.1 (by simpa using hj)
            rw [oa.2, ob.2] at hj
            rw [ite_eq_right hj]
            exact ih k n ν _ ρ ρ' m res' h hK' hn e
      · cases e
    · -- a jump
      rename_i j args _
      split at e
      · rename_i l hl
        obtain ⟨g1, g2⟩ := all_array h hl
        split at e
        · rename_i hs
          simp only [gtree, Option.some.injEq] at e ⊢
          subst e
          rw [g1]
          exact ⟨_, rfl, .jump (by simp [g2, hs])⟩
        · cases e
      · cases e
    · -- the end
      split at e
      · rename_i r' u' hr hu
        simp only [gtree, (h.vl hr).2, (h.vl hu).2, Option.some.injEq] at e
        subst e
        exact ⟨_, rfl, .done⟩
      · cases e
    · -- a call
      rename_i x regs u j args _
      split at e
      · rename_i regs' u' l hr hu hl
        split at e
        · rename_i hs
          have er := (all_array h hr).1
          simp only [gtree, er, (h.vl hu).2, Option.some.injEq] at e
          subst e
          refine ⟨_, rfl, .call ?_ fun y z => ?_⟩
          · rw [(all_array ((h.push 0 hn).push 0 (by simp [hn])) hl).2, hs]
          · exact (all_array ((h.push y hn).push z (by simp [hn])) hl).1.symm
        · cases e
      · cases e
    · cases e

/-! ## The graph -/

theorem same_ren {n : Nat} (h : ρ.size = n) : RenIs (sameRen n) ρ ρ where
  size := by simp [sameRen, h]
  is := by
    intro i x e
    simp only [sameRen, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn] at e
    split at e
    · rename_i hi; cases e; exact ⟨by simpa [Vl.ok, h] using hi, by simp [Vl.ev]⟩
    · cases e

/-- How many parameters a node has: the first has the program's two. -/
abbrev sizes (size : Nat → Nat) (j : Nat) : Nat := if j = 0 then 2 else size j

theorem sift_node (G : Graph) {j : Nat} {ρ : Vals} {m : GuestMem} {res' : Res} (hs : ρ.size = sizes size j) (e : gtree ver ((G.sift ver size).nodes.getD j .miss) ρ m = some res') :
    ∃ res, gtree ver (G.nodes.getD j .miss) ρ m = some res ∧ Alike (sizes size) res res' := by
  simp only [Graph.sift, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx] at e ⊢
  cases hj : G.nodes[j]? with
  | none => rw [hj] at e; cases e
  | some t =>
    rw [hj] at e
    exact sift_tree _ t _ _ _ ρ ρ m res' (same_ren hs) ⟨hs.symm, (fun b hb => by cases hb), (fun q hq => by cases hq)⟩ hs.symm e

theorem sift_seg (G : Graph) : ∀ (f j : Nat) (ρ : Vals) (m : GuestMem) (res' : Res), ρ.size = sizes size j → gseg ver (G.sift ver size) f j ρ m = some res' →
    ∃ res, gseg ver G f j ρ m = some res ∧ Alike (sizes size) res res'
  | 0, _, _, _, _, _, e => by cases e
  | f + 1, j, ρ, m, res', hs, e => by
    unfold gseg at e ⊢
    cases ht : gtree ver ((G.sift ver size).nodes.getD j .miss) ρ m with
    | none => rw [ht] at e; cases e
    | some r' =>
      obtain ⟨r, h1, h2⟩ := sift_node G hs ht
      rw [ht] at e
      rw [h1]
      cases h2 with
      | jump hj => exact sift_seg G f _ _ _ res' hj e
      | done => cases e; exact ⟨_, rfl, .done⟩
      | call a1 a2 => cases e; exact ⟨_, rfl, .call a1 a2⟩

theorem sift_run {sys : SyscallHandler} (G : Graph) {f : Nat} {out : Outcome} : ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (rd rp : ByteArray), ρ.size = sizes size j →
    grun ver sys (G.sift ver size) f n j ρ m rd rp = some out → grun ver sys G f n j ρ m rd rp = some out
  | 0, _, _, _, _, _, _, e => by cases e
  | n + 1, j, ρ, m, rd, rp, hs, e => by
    unfold grun at e ⊢
    cases ht : gseg ver (G.sift ver size) f j ρ m with
    | none => rw [ht] at e; cases e
    | some r' =>
      obtain ⟨r, h1, h2⟩ := sift_seg G f j ρ m r' hs ht
      rw [ht] at e
      rw [h1]
      cases h2 with
      | jump hj => cases e
      | done => exact e
      | call hz h =>
        dsimp only at e ⊢
        split at e
        · rename_i hu
          rw [ite_eq_left hu]
          split at e
          · rename_i q hq; rw [← h] at e; exact sift_run G n _ _ _ _ _ (by simp [hz]) e
          · cases e
        · cases e

/-- **Whatever was asked first or not at all, the answers are the graph's.** -/
theorem sift_answers {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {G : Graph} {F : Nat} (h : Answers P sys L G F) (size : Nat → Nat) : Answers P sys L (G.sift P.version size) F := by
  intro p hp f n hf hcu out hg ho
  exact h hp hf hcu (sift_run (size := size) G n 0 _ _ _ _ rfl hg) ho

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.sift_answers
