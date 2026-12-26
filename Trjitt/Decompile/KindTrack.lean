-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindWords

/-!
# A tree that follows the program

`Tracks`: from what is known (`σ`), the tree does what the program does, up to where it says nothing. `chk` decides one way to see that
(`chk_tracks`); a tree that was made one instruction after the other has it by construction (`KindWeave.lean`).

`kstep` looks at the first operations of a tree only. So it can be asked with the operations somebody means to write and nothing behind them:
what it says then holds whatever comes behind (`kstep_ops`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- An operation that gives a value. -/
def GOp.val : GOp → Nat
  | .store .. => 0
  | _ => 1

def vals (os : List GOp) : Nat := (os.map GOp.val).sum

/-- **The tree follows the program** from `σ`. The number: at most so many instructions and questions. -/
inductive Tracks (P : VerifiedProgram) (L : Lims) (C : CallSpec) (A : Array KSt) : Nat → KSt → GTree → Prop
  | miss {n σ} : Tracks P L C A n σ .miss
  | jump {n σ j args τ} : A[j]? = some τ → entails σ τ args = true → Tracks P L C A n σ (.jump j args)
  | call {n σ t} : callOk P C A σ t = true → Tracks P L C A (n + 1) σ t
  | one {n σ t σ' t'} : kstep P L σ t = some (.one σ' t') → Tracks P L C A n σ' t' → Tracks P L C A (n + 1) σ t
  | two {n σ t σ₁ t₁ σ₂ t₂} : kstep P L σ t = some (.two σ₁ t₁ σ₂ t₂) → Tracks P L C A n σ₁ t₁ → Tracks P L C A n σ₂ t₂ → Tracks P L C A (n + 1) σ t
  | halt {n σ t} : kstep P L σ t = some .halt → cutExitOk L σ = true → Tracks P L C A (n + 1) σ t
  /-- Handover cut for `G_pre`: flush registers, frame saves, and magic sentinel to `c.hoBase` and exit. -/
  | cut {n σ c vs u} : L.cut = some c → cutVals L σ c = some vs → σ.units = some u →
      Tracks P L C A n σ (wrap (cutStores c.hoBase vs) (.done (.k 0) u))
  /-- A question the program does not ask. -/
  | ask {n σ w32 c a b yes no} : a.ok σ.n = true → b.ok σ.n = true → Tracks P L C A n (σ.side w32 c a b true) yes → Tracks P L C A n (σ.side w32 c a b false) no →
      Tracks P L C A (n + 1) σ (.br w32 c a b yes no)
  /-- A word that the program does not load. -/
  | peek {n σ w a t} : a.ok σ.n = true → σ.fresh a w.bytes.toNat = true → Tracks P L C A n (σ.peek w a) t → Tracks P L C A (n + 1) σ (.op (.load w a) t)
  /-- A word that the program has stored and the graph has not. -/
  | pay {n σ w a x t} : σ.owes L w a x = true → Tracks P L C A n (σ.pay w a) t → Tracks P L C A (n + 1) σ (.op (.store w a x) t)
  /-- A call that moves or compares bytes, done word by word. -/
  | bytes {n σ ps last σ' os t} : direct P L C σ ps last = some (σ', os) → Tracks P L C A n σ' t → Tracks P L C A (n + charge) σ (wrap os t)
  /-- One instruction with the operations `os`, whatever comes behind them. -/
  | ops {n σ os σ' t} : kstep P L σ (wrap os .miss) = some (.one σ' .miss) → Tracks P L C A n σ' t → Tracks P L C A (n + 1) σ (wrap os t)

theorem chk_tracks {P : VerifiedProgram} {L : Lims} {C : CallSpec} {A : Array KSt} : ∀ (n : Nat) (σ : KSt) (t : GTree), chk P L C A n σ t = true → Tracks P L C A n σ t
  | 0, σ, t, h => by simp [chk] at h
  | n + 1, σ, t, h => by
    unfold chk at h
    split at h
    · exact .miss
    · dsimp only at h
      rw [Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · split at h
        · split at h
          · rename_i hτ; exact .jump hτ h
          · cases h
        · cases h
      · exact .call h
      · split at h
        · rename_i hs; exact .one hs (chk_tracks n _ _ h)
        · rename_i hs; rw [Bool.and_eq_true] at h; exact .two hs (chk_tracks n _ _ h.1) (chk_tracks n _ _ h.2)
        · rename_i hs; exact .halt hs h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .ask h.1.1.1 h.1.1.2 (chk_tracks n _ _ h.1.2) (chk_tracks n _ _ h.2)
          · simp only [Bool.and_eq_true] at h
            exact .peek h.1.1 h.1.2 (chk_tracks n _ _ h.2)
          · simp only [Bool.and_eq_true] at h
            exact .pay h.1 (chk_tracks n _ _ h.2)
          · cases h

/-! ## Only the first operations count -/

/-- A tree that `kstep` does not look into. -/
def GTree.inert : GTree → Bool
  | .jump .. | .miss => true
  | _ => false

/-- What `f` says of `os` with nothing behind, it says of `os` with anything behind. -/
def Front (n : Nat) (f : GTree → Option (KSt × GTree)) : Prop :=
  ∀ os σ', f (wrap os .miss) = some (σ', .miss) → σ'.n = n + vals os ∧ ∀ t, t.inert = true → f (wrap os t) = some (σ', t)

theorem wrap_miss {os : List GOp} (h : wrap os .miss = .miss) : os = [] := by cases os with | nil => rfl | cons o l => cases h

section
variable {σ : KSt}

theorem set_n (σ : KSt) (d : Reg) (x : Option Vl) : (σ.set d x).n = σ.n := rfl
theorem bound_n (σ : KSt) (a : Vl) (lo hi : UInt64) : (σ.bound a lo hi).n = σ.n := by
  rw [bound_only]

/-- Nothing is taken. -/
theorem front_id {σ' : KSt} {n : Nat} (h : σ'.n = n) : Front n fun t => some (σ', t) := by
  intro os τ e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  cases wrap_miss e
  exact ⟨by simpa [vals] using h, fun t _ => rfl⟩

theorem front_lose (op : AluOp) (d : Reg) : Front σ.n (σ.lose op d) := by
  unfold KSt.lose
  split
  · exact front_id rfl
  · intro os τ e; cases e

theorem front_mild (ver : Version) (w32 imm : Bool) (op : AluOp) (d : Reg) (a b : Vl) : Front σ.n (σ.mild ver w32 imm op d a b) := by
  unfold KSt.mild
  split
  · exact front_id rfl
  · exact front_lose op d

theorem front_alu (ver : Version) (w32 imm : Bool) (op : AluOp) (d : Reg) (a b : Option Vl) : Front σ.n (stepAlu ver σ w32 imm op d a b) := by
  unfold stepAlu
  split
  · split
    · exact front_id rfl
    · intro os τ e
      cases os with
      | nil =>
        obtain ⟨h1, h2⟩ := front_mild ver w32 imm op d _ _ [] τ e
        refine ⟨h1, fun t ht => ?_⟩
        have := h2 t ht
        cases t <;> first | (cases ht; done) | exact this
      | cons o l =>
        have bad : ∀ {τ x y}, σ.mild ver w32 imm op d x y (wrap (o :: l) .miss) ≠ some (τ, .miss) := by
          intro τ x y h; unfold KSt.mild KSt.lose at h; split at h
          · simp [wrap] at h
          · split at h <;> simp [wrap] at h
        cases o with
        | alu w' i' op' a' b' =>
          simp only [wrap, List.foldr_cons] at e ⊢
          split at e
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, e⟩ := e
            cases wrap_miss (os := l) e
            exact ⟨(gain_same σ w32 op _ _).1, fun t _ => by rw [ite_eq_left hc]; rfl⟩
          · exact absurd e bad
        | _ => exact absurd e bad
  · exact front_lose op d

theorem eat_front {o : GOp} {y : Vl} {τ : KSt} {os : List GOp} {u : GTree} (h : σ.eat o (wrap os .miss) = some (y, τ, u)) :
    ∃ l, os = o :: l ∧ u = wrap l .miss ∧ τ.n = σ.n + 1 ∧ ∀ t, σ.eat o (wrap os t) = some (y, τ, wrap l t) := by
  cases os with
  | nil => cases h
  | cons o' l =>
    simp only [KSt.eat, wrap, List.foldr_cons] at h
    split at h
    · rename_i e; subst e
      cases h
      exact ⟨l, rfl, rfl, rfl, fun t => by simp [KSt.eat, wrap]⟩
    · cases h

theorem maskOp_val (x : Vl) (w : MemWidth) : (maskOp x w).val = 1 := by unfold maskOp; split <;> rfl

theorem front_part (w : MemWidth) (d : Reg) (x : Vl) (n i : Nat) : Front σ.n (stepPart σ w d x n i) := by
  unfold stepPart
  split
  · exact front_id rfl
  · rename_i v c
    intro os τ h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨y, σ₁, u⟩, h1, h2⟩ := h
    -- the first of the two
    obtain ⟨l, e1, e2, e3⟩ : ∃ l, u = wrap l .miss ∧ σ₁.n + vals l = σ.n + vals os ∧
        ∀ t, (if i = 0 then some (Vl.v v c, σ, wrap os t) else σ.eat (.alu false true .rsh (.v v c) (.k (8 * i).toUInt64)) (wrap os t)) = some (y, σ₁, wrap l t) := by
      by_cases hi : i = 0
      · rw [ite_eq_left hi] at h1; cases h1; exact ⟨os, rfl, rfl, fun t => by rw [ite_eq_left hi]⟩
      · rw [ite_eq_right hi] at h1
        obtain ⟨l, rfl, r1, r2, r3⟩ := eat_front h1
        exact ⟨l, r1, by rw [r2]; simp only [vals, List.map_cons, List.sum_cons, GOp.val]; omega, fun t => by rw [ite_eq_right hi]; exact r3 t⟩
    subst e1
    rw [Option.map_eq_some_iff] at h2
    obtain ⟨⟨z, σ₂, u⟩, h2, h3⟩ := h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨g1, g2⟩ : σ₂.n = σ.n + vals os ∧ ∀ t, (if i + w.bytes.toNat = n then some (y, σ₁, wrap l t) else σ₁.eat (maskOp y w) (wrap l t)) = some (z, σ₂, t) := by
      dsimp only at h2
      by_cases hi : i + w.bytes.toNat = n
      · rw [ite_eq_left hi] at h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, h2⟩ := h2
        cases wrap_miss h2
        exact ⟨by simpa [vals] using e2, fun t => by rw [ite_eq_left hi]; rfl⟩
      · rw [ite_eq_right hi] at h2
        obtain ⟨l', rfl, r1, r2, r3⟩ := eat_front h2
        cases wrap_miss r1.symm
        exact ⟨by rw [r2, ← e2]; simp [vals, maskOp_val], fun t => by rw [ite_eq_right hi]; exact r3 t⟩
    refine ⟨by rw [bound_n]; exact g1, fun t _ => ?_⟩
    dsimp only
    rw [e3 t, Option.bind_some]
    dsimp only
    rw [g2 t]; rfl

theorem front_load (L : Lims) (w : MemWidth) (d : Reg) (a : Option Vl) : Front σ.n (stepLoad L σ w d a) := by
  unfold stepLoad
  split
  · intro os τ e; cases e
  · split
    · exact front_id rfl
    · split
      · exact front_id rfl
      · rename_i a' _ _ _ _
        have part : Front σ.n fun t => match σ.around a' w with
            | some (x, n, i) => match stepPart σ w d x n i t with
              | some q => some q
              | none => some (σ.set d none, t)
            | none => match σ.span a' with
              | some (l, h) => if L.own l (h + w.bytes.toNat - l) then some (σ.set d none, t) else none
              | none => none := by
          cases σ.around a' w with
          | none =>
            cases σ.span a' with
            | none => intro os τ e; cases e
            | some q =>
              dsimp only
              split
              · exact front_id rfl
              · intro os τ e; cases e
          | some q =>
            obtain ⟨x, n, i⟩ := q
            intro os τ e
            dsimp only at e ⊢
            cases hp : stepPart σ w d x n i (wrap os .miss) with
            | some q =>
              rw [hp] at e
              dsimp only at e
              cases e
              obtain ⟨h1, h2⟩ := front_part w d x n i os _ hp
              exact ⟨h1, fun t ht => by rw [h2 t ht]⟩
            | none =>
              rw [hp] at e
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, e⟩ := e
              cases wrap_miss e
              refine ⟨rfl, fun t ht => ?_⟩
              have : stepPart σ w d x n i t = none := by
                unfold stepPart at hp ⊢
                split at hp
                · cases hp
                · by_cases h0 : i = 0
                  · simp only [ite_eq_left h0, Option.bind_some, wrap, List.foldr_nil] at hp ⊢
                    by_cases h1 : i + w.bytes.toNat = n
                    · rw [ite_eq_left h1] at hp; cases hp
                    · rw [ite_eq_right h1]; cases t <;> first | (cases ht; done) | rfl
                  · rw [ite_eq_right h0]; cases t <;> first | (cases ht; done) | rfl
              rw [show wrap [] t = t from rfl, this]
        intro os τ e
        cases os with
        | nil =>
          obtain ⟨h1, h2⟩ := part [] τ e
          refine ⟨h1, fun t ht => ?_⟩
          have := h2 t ht
          cases t <;> first | (cases ht; done) | exact this
        | cons o l =>
          cases o with
          | load w' a' =>
            simp only [wrap, List.foldr_cons] at e
            split at e
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, e⟩ := e
              cases wrap_miss (os := l) e
              refine ⟨by rw [bound_n]; rfl, fun t _ => ?_⟩
              simp only [wrap, List.foldr_cons, List.foldr_nil]
              rw [ite_eq_left hc]
            · rename_i hc
              obtain ⟨h1, h2⟩ := part (.load w' a' :: l) τ e
              refine ⟨h1, fun t ht => ?_⟩
              have := h2 t ht
              simp only [wrap, List.foldr_cons] at this ⊢
              rw [ite_eq_right hc]; exact this
          | _ => exact part _ τ e

theorem front_drop (L : Lims) (τ : KSt) (w : MemWidth) (a : Vl) : Front τ.n (dropStore L τ w a) := by
  unfold dropStore
  split
  · split
    · exact front_id rfl
    · intro os τ e; cases e
  · intro os τ e; cases e

theorem front_store (L : Lims) (w : MemWidth) (a x : Option Vl) : Front σ.n (stepStore L σ w a x) := by
  unfold stepStore
  split
  · rename_i a
    have drop := front_drop L (σ.put w a x) w a
    intro os τ e
    cases os with
    | nil =>
      obtain ⟨h1, h2⟩ := drop [] τ e
      refine ⟨h1, fun t ht => ?_⟩
      have := h2 t ht
      cases t <;> first | (cases ht; done) | exact this
    | cons o l =>
      cases o with
      | store w' a' x' =>
        simp only [wrap, List.foldr_cons] at e
        split at e
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, e⟩ := e
          cases wrap_miss (os := l) e
          refine ⟨rfl, fun t _ => ?_⟩
          simp only [wrap, List.foldr_cons, List.foldr_nil]
          rw [ite_eq_left hc]
        · rename_i hc
          obtain ⟨h1, h2⟩ := drop (.store w' a' x' :: l) τ e
          refine ⟨h1, fun t ht => ?_⟩
          have := h2 t ht
          simp only [wrap, List.foldr_cons] at this ⊢
          rw [ite_eq_right hc]; exact this
      | _ => exact drop _ τ e
  · intro os τ e; cases e

/-- What `kstep` does for a change of byte order. -/
def endStep (σ : KSt) (e : EndianKind) (d : Reg) (t : GTree) : Option (KSt × GTree) := match σ.reg d, t with
    | some (.k c), t => some (σ.set d (some (.k (evalEndian e c))), t)
    | some a, .op (.endian e' a') t' => if e = e' ∧ a = a' then some (σ.def d, t') else some (σ.set d none, t)
    | _, t => some (σ.set d none, t)

theorem front_endian (e : EndianKind) (d : Reg) : Front σ.n (endStep σ e d) := by
  intro os τ h
  unfold endStep at h ⊢
  have lost : ∀ {u : GTree}, some (σ.set d none, u) = some (τ, GTree.miss) → τ = σ.set d none ∧ u = .miss := fun h => by cases h; exact ⟨rfl, rfl⟩
  cases hr : σ.reg d with
  | none =>
    rw [hr] at h
    cases os with
    | nil =>
      obtain ⟨rfl, -⟩ := lost h
      exact ⟨rfl, fun t ht => by cases t <;> rfl⟩
    | cons o l => cases o <;> cases (lost h).2
  | some a =>
    rw [hr] at h
    cases a with
    | k c =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases wrap_miss h
      exact ⟨rfl, fun t _ => rfl⟩
    | v i c =>
      cases os with
      | nil =>
        obtain ⟨rfl, -⟩ := lost h
        exact ⟨rfl, fun t ht => by cases t <;> first | (cases ht; done) | rfl⟩
      | cons o l =>
        cases o with
        | endian e' a' =>
          simp only [wrap, List.foldr_cons] at h ⊢
          split at h
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, h⟩ := h
            cases wrap_miss (os := l) h
            exact ⟨rfl, fun t _ => by rw [ite_eq_left hc]; rfl⟩
          · cases (lost h).2
        | _ => cases (lost h).2

theorem front_go {n nx : Nat} {f : GTree → Option (KSt × GTree)} (hf : Front n f) {os : List GOp} {σ' : KSt}
    (h : ((f (wrap os .miss)).map fun (σ, t) => Next.one (σ.next nx) t) = some (.one σ' .miss)) :
    σ'.n = n + vals os ∧ ∀ t, t.inert = true → ((f (wrap os t)).map fun (σ, t) => Next.one (σ.next nx) t) = some (.one σ' t) := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨τ, u⟩, h1, h2⟩ := h
  simp only [Next.one.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨g1, g2⟩ := hf os τ h1
  exact ⟨g1, fun t ht => by rw [g2 t ht]; rfl⟩

theorem push_n {σ τ : KSt} {ret : Nat} {bump : UInt64} (h : pushFrame σ ret bump = some τ) : τ.n = σ.n := by
  unfold pushFrame at h; split at h <;> cases h; rfl

theorem pop_n {σ τ : KSt} {ret : Nat} (h : popFrame σ = some (τ, ret)) : τ.n = σ.n := by
  unfold popFrame at h
  split at h
  · cases h
  · split at h <;> cases h; rfl

theorem front_call {pc : Nat} {f : Option KSt} (hf : ∀ τ, f = some τ → τ.n = σ.n) {os : List GOp} {σ' : KSt}
    (h : (f.map fun σ => Next.one (σ.next pc) (wrap os .miss)) = some (.one σ' .miss)) :
    σ'.n = σ.n + vals os ∧ ∀ t, t.inert = true → (f.map fun σ => Next.one (σ.next pc) (wrap os t)) = some (.one σ' t) := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨τ, rfl, h2⟩ := h
  simp only [Next.one.injEq] at h2
  obtain ⟨rfl, h2⟩ := h2
  cases wrap_miss h2
  exact ⟨by simpa [vals, KSt.next] using hf τ rfl, fun t _ => rfl⟩

theorem front_branch {w32 : Bool} {c : JmpCond} {a b : Option Vl} {taken nx : Nat} {os : List GOp} {σ' : KSt} (h : kstep.branch σ w32 c a b taken nx (wrap os .miss) = some (.one σ' .miss)) :
    σ'.n = σ.n + vals os ∧ ∀ t, t.inert = true → kstep.branch σ w32 c a b taken nx (wrap os t) = some (.one σ' t) := by
  unfold kstep.branch at h ⊢
  split at h
  · simp only [Option.some.injEq, Next.one.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases wrap_miss h
    exact ⟨rfl, fun t _ => rfl⟩
  · split at h
    · split at h <;> cases h
    · cases h
  · cases h

/-- **What an instruction does with some operations does not depend on what comes behind them.** -/
theorem kstep_ops {P : VerifiedProgram} {L : Lims} {os : List GOp} {σ' : KSt} (h : kstep P L σ (wrap os .miss) = some (.one σ' .miss)) :
    σ'.n = σ.n + vals os ∧ ∀ t, t.inert = true → kstep P L σ (wrap os t) = some (.one σ' t) := by
  unfold kstep at h ⊢
  by_cases hlt : σ.pc ≥ P.numSlots
  · rw [ite_eq_left hlt] at h; cases h
  rw [ite_eq_right hlt] at h
  simp only [ite_eq_right hlt]
  cases hi : P.insns[σ.pc]! with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    dsimp only at h ⊢
    cases i with
    | alu64Imm op d imm | alu64Reg op d s | alu32Imm op d imm | alu32Reg op d s =>
      dsimp only at h ⊢
      split at h
      · rename_i hd; simp only [ite_eq_left hd]; exact front_go (front_alu _ _ _ _ _ _ _) h
      · cases h
    | endian e d =>
      dsimp only at h ⊢
      split at h
      · rename_i hd; simp only [ite_eq_left hd]
        have key : ∀ t : GTree, (match σ.reg d, t with
            | some (.k c), t => Option.map (fun (τ, u) => Next.one (τ.next (σ.pc + (Insn.endian e d).slots)) u) (some (σ.set d (some (.k (evalEndian e c))), t))
            | some a, .op (.endian e' a') t' => if e = e' ∧ a = a' then Option.map (fun (τ, u) => Next.one (τ.next (σ.pc + (Insn.endian e d).slots)) u) (some (σ.def d, t')) else Option.map (fun (τ, u) => Next.one (τ.next (σ.pc + (Insn.endian e d).slots)) u) (some (σ.set d none, t))
            | _, t => Option.map (fun (τ, u) => Next.one (τ.next (σ.pc + (Insn.endian e d).slots)) u) (some (σ.set d none, t))) = Option.map (fun (τ, u) => Next.one (τ.next (σ.pc + (Insn.endian e d).slots)) u) (endStep σ e d t) := by
          intro t
          unfold endStep
          split
          · rfl
          · split <;> rfl
          · rfl
        obtain ⟨g1, g2⟩ := front_go (nx := σ.pc + (Insn.endian e d).slots) (os := os) (front_endian (σ := σ) e d) ((key _).symm.trans h)
        exact ⟨g1, fun t ht => (key _).trans (g2 t ht)⟩
      · cases h
    | lddw d c =>
      dsimp only at h ⊢
      split at h
      · rename_i hd; simp only [ite_eq_left hd]; exact front_go (f := fun t => some (σ.set d (some (.k c)), t)) (front_id rfl) h
      · cases h
    | ldx w d s off =>
      dsimp only at h ⊢
      split at h
      · rename_i hd; simp only [ite_eq_left hd]; exact front_go (front_load _ _ _ _) h
      · cases h
    | stx w d s off => exact front_go (front_store _ _ _ _) h
    | stImm w d off imm => exact front_go (front_store _ _ _ _) h
    | ja off =>
      simp only [Option.some.injEq, Next.one.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases wrap_miss h
      exact ⟨rfl, fun t _ => rfl⟩
    | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact front_branch h
    | callImm tgt =>
      dsimp only at h ⊢
      split at h
      · cases h
      · rename_i hd; simp only [ite_eq_right hd]; exact front_call (fun τ h => push_n h) h
    | callReg r =>
      dsimp only at h ⊢
      split at h
      · split at h
        · cases h
        · rename_i hd; simp only [ite_eq_right hd]; exact front_call (fun τ h => push_n h) h
      · cases h
    | exit =>
      dsimp only at h ⊢
      split at h
      · rename_i τ ret hp
        simp only [Option.some.injEq, Next.one.injEq] at h
        obtain ⟨rfl, h⟩ := h
        cases wrap_miss h
        exact ⟨by simpa [vals, KSt.next] using pop_n hp, fun t _ => rfl⟩
      · split at h
        · split at h <;> cases h
        · cases h
    | callSyscall x => cases h

/-! ## What the operations do -/

def gops (ver : Version) : List GOp → Vals → GuestMem → Option (Vals × GuestMem)
  | [], ρ, m => some (ρ, m)
  | o :: l, ρ, m => (gop ver ρ m o).bind fun q => gops ver l q.1 q.2

theorem gtree_wrap (ver : Version) (t : GTree) : ∀ (os : List GOp) (ρ : Vals) (m : GuestMem), gtree ver (wrap os t) ρ m = (gops ver os ρ m).bind fun q => gtree ver t q.1 q.2
  | [], ρ, m => rfl
  | o :: l, ρ, m => by
    simp only [wrap, List.foldr_cons, gtree, gops, Option.bind_assoc]
    congr 1; funext q; exact gtree_wrap ver t l q.1 q.2

theorem gop_size {ver : Version} {ρ : Vals} {m : GuestMem} {o : GOp} {q : Vals × GuestMem} (h : gop ver ρ m o = some q) : q.1.size = ρ.size + o.val := by
  cases o <;> simp only [gop, Option.map_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, _, rfl⟩ := h; simp [GOp.val]
  · subst h; simp [GOp.val]
  · obtain ⟨_, _, rfl⟩ := h; simp [GOp.val]
  · obtain ⟨_, _, rfl⟩ := h; simp [GOp.val]

theorem gops_size {ver : Version} : ∀ {os : List GOp} {ρ : Vals} {m : GuestMem} {q : Vals × GuestMem}, gops ver os ρ m = some q → q.1.size = ρ.size + vals os
  | [], _, _, _, h => by cases h; simp [vals]
  | o :: l, ρ, m, q, h => by
    rw [gops, Option.bind_eq_some_iff] at h
    obtain ⟨r, h1, h2⟩ := h
    have := gops_size h2
    rw [this, gop_size h1]; simp [vals]; omega

/-- All variables, as they are. -/
def allVars (n : Nat) : Array Vl := (Array.range n).map (.v · 0)

theorem allVars_ev (ρ : Vals) : (allVars ρ.size).map (·.ev ρ) = ρ := by
  apply Array.ext
  · simp [allVars]
  · intro i h1 h2
    simp [allVars, Vl.ev, Array.getD_eq_getD_getElem?, h2]

/-- **One instruction with its operations**, whatever comes behind them. -/
theorem ops_sound {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} (hg : P.cfg.enableStackFrameGaps = false) {os : List GOp} {σ' : KSt} {ρ : Vals} {m : GuestMem}
    (hs : kstep P L σ (wrap os .miss) = some (.one σ' .miss)) (hn : ρ.size = σ.n) (t : GTree) :
    Fails P sys L σ (wrap os t) ρ m ∨ Follow P sys L σ σ' (wrap os t) t ρ m := by
  obtain ⟨h1, h2⟩ := kstep_ops hs
  rcases kstep_sound (sys := sys) (m := m) hg (h2 (.jump 0 (allVars σ'.n)) rfl) hn with ⟨g1, g2⟩ | ⟨ρ', m', f1, f2, f3, f4, f5, f6⟩
  · refine .inl ⟨?_, g2⟩
    rw [gtree_wrap] at g1 ⊢
    cases hq : gops P.version os ρ m with
    | none => rfl
    | some q => rw [hq] at g1; cases g1
  · refine .inr ⟨ρ', m', ?_, f2, f3, f4, ?_, f6⟩
    rotate_left
    · rcases f5 with rfl | ⟨w, a, x, k, e, hst⟩
      · exact .inl rfl
      · cases os with
        | nil => cases e
        | cons o l => simp only [wrap, List.foldr_cons, GTree.op.injEq] at e; exact .inr ⟨w, a, x, wrap l t, by rw [e.1]; rfl, hst⟩
    rw [gtree_wrap] at f1 ⊢
    cases hq : gops P.version os ρ m with
    | none => rw [hq] at f1; cases f1
    | some q =>
      rw [hq] at f1
      simp only [Option.bind_some, gtree, Option.some.injEq, Res.jump.injEq, true_and] at f1 ⊢
      have hz : q.1.size = σ'.n := by rw [gops_size hq, hn, h1]
      rw [← hz, allVars_ev, hz, ← f2, allVars_ev] at f1
      rw [f1.1, f1.2]

end
end Trjitt.Decompile.Kind
