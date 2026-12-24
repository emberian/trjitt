import Trjitt.Backend.Arm64RelocEmit

/-!
# Branches and bindings along the ARM64 driver

`Run C B Q x y`: the driver came from `x` to `y`, and in `y` every conditional branch recorded on the way names an id that is bound,
or one of `C`, which is bound later. The ids of `B` are bound in `y`. Bound means an offset other than 0: the prologue stands there.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim

/-- An offset between the bytes `lo` and `hi`, on a word. -/
def Off (lo hi : Nat) (v : UInt32) : Prop := lo ≤ v.toNat ∧ v.toNat ≤ hi ∧ v.toNat % 4 = 0

/-- Both parts can be indexed by 32 bits. -/
def Small (y : Cur) : Prop := y.1.bytes.size < 2 ^ 32 ∧ y.2.size < 2 ^ 32

abbrev No : UInt32 → Prop := fun _ => False

/-- What `Grew` says of sizes and of the order of the recorded words; appending the cold pool keeps it too. -/
structure Rise (b b' : CodeBuf) : Prop where
  le : b.bytes.size ≤ b'.bytes.size
  al : b.bytes.size % 4 = 0 → b'.bytes.size % 4 = 0
  wf : b'.bytes.size < 2 ^ 32 → CodeBufFixupsWf b → CodeBufFixupsWf b'

theorem Grew.rise {b b' : CodeBuf} (h : Grew b b') : Rise b b' := ⟨h.le, h.al, h.wf⟩

theorem Rise.trans {a b c : CodeBuf} (h1 : Rise a b) (h2 : Rise b c) : Rise a c :=
  ⟨Nat.le_trans h1.le h2.le, fun h => h2.al (h1.al h), fun h w => h2.wf h (h1.wf (Nat.lt_of_le_of_lt h2.le h) w)⟩

structure Run (C B : UInt32 → Prop) (Q : Fixup → Prop) (x y : Cur) : Prop where
  buf : Rise x.1 y.1
  tab : x.2.size ≤ y.2.size
  off : Small y → x.1.bytes.size % 4 = 0 → 0 < x.1.bytes.size → ∀ i : Nat, (y.2[i]! = x.2[i]! ∨ Off x.1.bytes.size y.1.bytes.size y.2[i]!) ∧ (x.2[i]! ≠ 0 → y.2[i]! ≠ 0)
  fix : Small y → x.1.bytes.size % 4 = 0 → 0 < x.1.bytes.size → ∀ f ∈ y.1.fixups.toList, f ∈ x.1.fixups.toList ∨
    (x.1.bytes.size ≤ f.1.toNat ∧ f.1.toNat % 4 = 0 ∧ f.1.toNat + 4 ≤ y.1.bytes.size ∧
      Aim (fun t => C t ∨ y.2[t.toNat]! ≠ 0) (fun _ => Q f) y.2.size f.2.1 f.2.2)
  bnd : Small y → x.1.bytes.size % 4 = 0 → 0 < x.1.bytes.size → ∀ t, B t → y.2[t.toNat]! ≠ 0

variable {C B : UInt32 → Prop} {Q : Fixup → Prop} {x y z : Cur}

theorem Small.of_run (h : Small z) (r : Run C B Q y z) : Small y := ⟨Nat.lt_of_le_of_lt r.buf.le h.1, Nat.lt_of_le_of_lt r.tab h.2⟩

theorem Aim.imp {C C' T T' : UInt32 → Prop} {N N' : Nat} {t : UInt32} {k : UInt8} (h : Aim C T N t k) (hN : N ≤ N') (hC : C t → C' t) (hT : T t → T' t) : Aim C' T' N' t k :=
  ⟨Nat.lt_of_lt_of_le h.1 hN, h.2.imp id (Or.imp (fun h => ⟨h.1, hC h.2⟩) (fun h => ⟨h.1, hT h.2⟩))⟩

theorem Run.refl (x : Cur) : Run C No Q x x := ⟨(Grew.refl _).rise, Nat.le_refl _, fun _ _ _ _ => ⟨.inl rfl, id⟩, fun _ _ _ _ h => .inl h, fun _ _ _ _ h => h.elim⟩

theorem Run.trans {D : UInt32 → Prop} (h1 : Run C D Q x y) (h2 : Run C B Q y z) : Run C (fun t => B t ∨ D t) Q x z where
  buf := h1.buf.trans h2.buf
  tab := Nat.le_trans h1.tab h2.tab
  off hs ha hp i := by
    have l1 := h1.buf.le; have l2 := h2.buf.le
    obtain ⟨a1, a2⟩ := h1.off (hs.of_run h2) ha hp i
    obtain ⟨b1, b2⟩ := h2.off hs (h1.buf.al ha) (by omega) i
    refine ⟨?_, fun h => b2 (a2 h)⟩
    unfold Off at *
    rcases b1 with b1 | b1
    · rw [b1]
      exact a1.imp id (fun h => ⟨h.1, by omega, h.2.2⟩)
    · exact .inr ⟨by omega, b1.2⟩
  fix hs ha hp f hf := by
    have l1 := h1.buf.le; have l2 := h2.buf.le
    rcases h2.fix hs (h1.buf.al ha) (by omega) f hf with h | ⟨p1, p2, p3, p4⟩
    · rcases h1.fix (hs.of_run h2) ha hp f h with h | ⟨p1, p2, p3, p4⟩
      · exact .inl h
      · exact .inr ⟨p1, p2, by omega, p4.imp h2.tab (Or.imp id (h2.off hs (h1.buf.al ha) (by omega) _).2) id⟩
    · exact .inr ⟨by omega, p2, p3, p4⟩
  bnd hs ha hp t ht := by
    have l1 := h1.buf.le
    rcases ht with ht | ht
    · exact h2.bnd hs (h1.buf.al ha) (by omega) t ht
    · exact (h2.off hs (h1.buf.al ha) (by omega) _).2 (h1.bnd (hs.of_run h2) ha hp t ht)

/-- Fewer promises: what is bound at the end is no longer owed. -/
theorem Run.mono {C' B' : UInt32 → Prop} {Q' : Fixup → Prop} (h : Run C B Q x y) (hB : ∀ t, B' t → B t) (hC : ∀ t, t.toNat < y.2.size → C t → C' t ∨ B t)
    (hQ : ∀ f : Fixup, x.1.bytes.size ≤ f.1.toNat → f.1.toNat + 4 ≤ y.1.bytes.size → Q f → Q' f) : Run C' B' Q' x y where
  buf := h.buf
  tab := h.tab
  off := h.off
  fix hs ha hp f hf := by
    rcases h.fix hs ha hp f hf with h' | ⟨p1, p2, p3, p4⟩
    · exact .inl h'
    · exact .inr ⟨p1, p2, p3, p4.imp (Nat.le_refl _) (fun h' => h'.elim (fun h' => (hC _ p4.1 h').elim .inl (fun b => .inr (h.bnd hs ha hp _ b))) .inr) (hQ f p1 p3)⟩
  bnd hs ha hp t ht := h.bnd hs ha hp t (hB t ht)

theorem Run.weak {C' B' : UInt32 → Prop} (h : Run C B Q x y) (hB : ∀ t, B' t → B t) (hC : ∀ t, C t → C' t) : Run C' B' Q x y :=
  h.mono hB (fun t _ h => .inl (hC t h)) (fun _ _ _ h => h)

/-- Emission alone. -/
theorem Run.emit {T : UInt32 → Prop} {N : Nat} {b : CodeBuf} {o : Array UInt32} (r : Run C B Q x (b, o)) {b' : CodeBuf}
    (h : Em (fun t => C t ∨ B t) T N b b') (hN : N ≤ o.size) (hT : ∀ f : Fixup, b.bytes.size ≤ f.1.toNat → f.1.toNat + 4 ≤ b'.bytes.size → T f.2.1 → Q f) : Run C B Q x (b', o) where
  buf := r.buf.trans h.toGrew.rise
  tab := r.tab
  off hs ha hp i := by
    have l := h.le
    have := r.off ⟨Nat.lt_of_le_of_lt l hs.1, hs.2⟩ ha hp i
    exact ⟨this.1.imp id (fun h => ⟨h.1, Nat.le_trans h.2.1 l, h.2.2⟩), this.2⟩
  fix hs ha hp f hf := by
    have l := h.le; have l0 := r.buf.le
    have hs' : Small (b, o) := ⟨Nat.lt_of_le_of_lt l hs.1, hs.2⟩
    dsimp only at l0 ⊢
    rcases h.new hs.1 (r.buf.al ha) f hf with h' | ⟨p1, p2, p3, p4⟩
    · rcases r.fix hs' ha hp f h' with h' | ⟨p1, p2, p3, p4⟩
      · exact .inl h'
      · dsimp only at p3
        exact .inr ⟨p1, p2, by omega, p4⟩
    · exact .inr ⟨by omega, p2, p3, p4.imp hN (Or.imp id (r.bnd hs' ha hp _)) (hT f p1 p3)⟩
  bnd hs ha hp := r.bnd ⟨Nat.lt_of_le_of_lt h.le hs.1, hs.2⟩ ha hp

/-- A fresh id. -/
theorem Run.push {b : CodeBuf} {o : Array UInt32} (r : Run C B Q x (b, o)) : Run C B Q x (b, o.push 0) := by
  have g : ∀ i : Nat, (o.push 0)[i]! = o[i]! := fun i => by
    by_cases h : i < o.size
    · exact push_get 0 h
    · by_cases h' : i = o.size
      · subst h'; simp; rfl
      · have h2 : ¬ i < (o.push 0).size := by rw [Array.size_push]; omega
        simp only [getElem!_def, Array.getElem?_eq_none (Nat.le_of_not_lt h2), Array.getElem?_eq_none (Nat.le_of_not_lt h)]
  have s : Small (b, o.push 0) → Small (b, o) := fun h => ⟨h.1, by have := h.2; rw [Array.size_push] at this; exact Nat.lt_of_succ_lt this⟩
  refine ⟨r.buf, by have := r.tab; dsimp only at this ⊢; rw [Array.size_push]; omega, fun hs ha hp i => ?_, fun hs ha hp f hf => ?_, fun hs ha hp t ht => ?_⟩
  · show ((o.push 0)[i]! = _ ∨ Off _ _ (o.push 0)[i]!) ∧ (_ → (o.push 0)[i]! ≠ 0)
    rw [g i]; exact r.off (s hs) ha hp i
  · rcases r.fix (s hs) ha hp f hf with h | ⟨p1, p2, p3, p4⟩
    · exact .inl h
    · exact .inr ⟨p1, p2, p3, p4.imp (by show o.size ≤ (o.push 0).size; rw [Array.size_push]; omega) (Or.imp id (fun h => by show (o.push 0)[_]! ≠ 0; rw [g]; exact h)) id⟩
  · show (o.push 0)[_]! ≠ 0
    rw [g]; exact r.bnd (s hs) ha hp t ht

/-- Binding `t` here pays for `t`. -/
theorem Run.bind {b : CodeBuf} {o : Array UInt32} (t : UInt32) (r : Run (fun u => C u ∨ u = t) (fun u => B u ∧ u ≠ t) Q x (b, o)) (ht : t.toNat < o.size) :
    Run C (fun u => B u ∨ u = t) Q x (b, o.set! t.toNat b.bytes.size.toUInt32) := by
  have s : Small (b, o.set! t.toNat b.bytes.size.toUInt32) → Small (b, o) := fun h => ⟨h.1, by have := h.2; rwa [set_size] at this⟩
  have l := r.buf.le
  dsimp only at l
  have v : b.bytes.size < 2 ^ 32 → 0 < x.1.bytes.size → b.bytes.size.toUInt32 ≠ 0 := fun h1 h2 e => by
    have := congrArg UInt32.toNat e
    rw [small_id h1] at this
    have : b.bytes.size = 0 := this
    omega
  have key : b.bytes.size < 2 ^ 32 → 0 < x.1.bytes.size → ∀ i : Nat, o[i]! ≠ 0 ∨ i = t.toNat → (o.set! t.toNat b.bytes.size.toUInt32)[i]! ≠ 0 := fun h1 h2 i h => by
    by_cases e : t.toNat = i
    · subst e; rw [set_get _ ht]; exact v h1 h2
    · rw [set_get_ne _ e]; exact h.resolve_right (fun h => e h.symm)
  refine ⟨r.buf, by show _ ≤ (Array.set! _ _ _).size; rw [set_size]; exact r.tab, fun hs ha hp i => ⟨?_, fun h => ?_⟩, fun hs ha hp f hf => ?_, fun hs ha hp u hu => ?_⟩
  · dsimp only
    by_cases e : t.toNat = i
    · subst e
      rw [set_get _ ht]
      have := small_id hs.1
      dsimp only at this
      exact .inr ⟨by rw [this]; exact l, by rw [this]; exact Nat.le_refl _, by rw [this]; exact r.buf.al ha⟩
    · rw [set_get_ne _ e]; exact (r.off (s hs) ha hp i).1
  · exact key hs.1 hp i (.inl ((r.off (s hs) ha hp i).2 h))
  · rcases r.fix (s hs) ha hp f hf with h | ⟨p1, p2, p3, p4⟩
    · exact .inl h
    · refine .inr ⟨p1, p2, p3, p4.imp (by show o.size ≤ (Array.set! _ _ _).size; rw [set_size]; exact Nat.le_refl _) (fun h => ?_) id⟩
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (key hs.1 hp _ (.inr (congrArg _ h)))
      · exact .inr (key hs.1 hp _ (.inl h))
  · by_cases e : u = t
    · exact key hs.1 hp _ (.inr (congrArg _ e))
    · exact key hs.1 hp _ (.inl (r.bnd (s hs) ha hp u ⟨hu.resolve_right e, e⟩))

/-- Binding an id some `n`, given as a number. -/
theorem Run.bindN {b : CodeBuf} {o : Array UInt32} (n : Nat) (r : Run (fun u => C u ∨ u.toNat = n) (fun u => B u ∧ u.toNat ≠ n) Q x (b, o)) (hn : n < o.size) :
    Run C (fun u => B u ∨ u.toNat = n) Q x (b, o.set! n.toUInt32.toNat b.bytes.size.toUInt32) := by
  by_cases h32 : n < 2 ^ 32
  · have e := small_id h32
    refine ((r.weak (C' := fun u => C u ∨ u = n.toUInt32) (B' := fun u => B u ∧ u ≠ n.toUInt32) (fun u h => ⟨h.1, fun h' => h.2 (UInt32.toNat_inj.mp (h'.trans e.symm))⟩)
      (fun u h => h.imp id (fun h' => UInt32.toNat_inj.mp (h'.trans e.symm)))).bind n.toUInt32 (by rw [e]; exact hn)).weak (fun u h => h.imp id (fun h' => UInt32.toNat_inj.mp (h'.trans e.symm))) (fun _ h => h)
  · have big : ¬ Small (b, o.set! n.toUInt32.toNat b.bytes.size.toUInt32) := fun h => by have := h.2; rw [set_size] at this; omega
    exact ⟨r.buf, by show _ ≤ (Array.set! _ _ _).size; rw [set_size]; exact r.tab, fun h => (big h).elim, fun h => (big h).elim, fun h => (big h).elim⟩

/-- Binding `n` here; nothing owed it. -/
theorem Run.set {b : CodeBuf} {o : Array UInt32} (n : Nat) (r : Run C No Q x (b, o)) (hn : n < o.size) :
    Run C (fun u => u.toNat = n) Q x (b, o.set! n.toUInt32.toNat b.bytes.size.toUInt32) :=
  ((r.weak (B' := fun u => No u ∧ u.toNat ≠ n) (C' := fun u => C u ∨ u.toNat = n) (fun _ h => h.1) (fun _ h => .inl h)).bindN n hn).weak (fun _ h => .inr h) (fun _ h => h)

/-- Binding `n` to a word already behind `x`. -/
theorem Run.label {b : CodeBuf} {o : Array UInt32} (n : Nat) (v : UInt32) (r : Run C B Q x (b, o)) (hn : n < o.size)
    (hv : Small (b, o) → x.1.bytes.size % 4 = 0 → Off x.1.bytes.size b.bytes.size v) : Run C B Q x (b, o.set! n v) := by
  have s : Small (b, o.set! n v) → Small (b, o) := fun h => ⟨h.1, by have := h.2; rwa [set_size] at this⟩
  have key : Small (b, o) → x.1.bytes.size % 4 = 0 → 0 < x.1.bytes.size → ∀ i : Nat, o[i]! ≠ 0 → (o.set! n v)[i]! ≠ 0 := fun h1 ha hp i h => by
    by_cases e : n = i
    · subst e
      rw [set_get _ hn]
      intro hz
      have := (hv h1 ha).1
      rw [hz] at this
      exact absurd this (by show ¬ _ ≤ 0; omega)
    · rw [set_get_ne _ e]; exact h
  refine ⟨r.buf, by show _ ≤ (Array.set! _ _ _).size; rw [set_size]; exact r.tab, fun hs ha hp i => ⟨?_, fun h => ?_⟩, fun hs ha hp f hf => ?_, fun hs ha hp u hu => key (s hs) ha hp _ (r.bnd (s hs) ha hp u hu)⟩
  · dsimp only
    by_cases e : n = i
    · subst e; rw [set_get _ hn]; exact .inr (hv (s hs) ha)
    · rw [set_get_ne _ e]; exact (r.off (s hs) ha hp i).1
  · exact key (s hs) ha hp i ((r.off (s hs) ha hp i).2 h)
  · rcases r.fix (s hs) ha hp f hf with h | ⟨p1, p2, p3, p4⟩
    · exact .inl h
    · exact .inr ⟨p1, p2, p3, p4.imp (by show o.size ≤ (Array.set! _ _ _).size; rw [set_size]; exact Nat.le_refl _) (Or.imp id (key (s hs) ha hp _)) id⟩

#trjitt_verify_axioms Run.trans
#trjitt_verify_axioms Run.bindN

end Trjitt.Backend.Arm64Driver
