import Trjitt.Backend.Arm64RelocRun

/-!
# The cold stepper binds the labels it branches to

`Step C n m S x y`: a `Run` whose ids from `n` on are bound in `y`, but for those listed in `S`. Read from the end of the stepper to its start,
each binding adds its label to `S`, and at the start `S` holds all of them.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim
open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdCase Trjitt.Backend.Arm64ColdStepper.emitArm64ReloadGuestRegs
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases Trjitt.Backend.Arm64ColdStepper.emitArm64RefreshFrameTop
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdJccDispatch Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMidCases
  Trjitt.Backend.Arm64ColdStepper.emitArm64MidCallPush
  from Trjitt.Backend.Arm64ColdStepper

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

structure Step (C : UInt32 → Prop) (n m : Nat) (S : List Nat) (x y : Cur) : Prop where
  run : Run C No (fun _ => False) x y
  lo  : m ≤ y.2.size
  bnd : Small y → x.1.bytes.size % 4 = 0 → 0 < x.1.bytes.size → ∀ i, n ≤ i → i < y.2.size → y.2[i]! ≠ 0 ∨ i ∈ S

variable {C : UInt32 → Prop} {n m : Nat} {S : List Nat} {x p : Cur} {b : CodeBuf} {o : Array UInt32}

/-- Beyond 32 bits there is nothing to show. -/
theorem Step.wlog {y : Cur} (hb : Rise x.1 y.1) (ht : x.2.size ≤ y.2.size) (hm : m ≤ y.2.size) (h : Small y → Step C n m S x y) : Step C n m S x y :=
  ⟨⟨hb, ht, fun s => (h s).run.off s, fun s => (h s).run.fix s, fun s => (h s).run.bnd s⟩, hm, fun s => (h s).bnd s⟩

theorem Step.refl (x : Cur) : Step C x.2.size 0 S x x := ⟨.refl x, Nat.zero_le _, fun _ _ _ i h1 h2 => by omega⟩

theorem Step.emit (h : Step C n m S x (b, o)) {N : Nat} {b' : CodeBuf} (e : Em C No N b b') (hN : N ≤ o.size) : Step C n m S x (b', o) :=
  ⟨h.run.emit (e.mono (fun _ _ h => .inl h) (fun _ h => h) (Nat.le_refl _)) hN (fun _ _ _ h => h), h.lo,
    fun s ha hp => h.bnd ⟨Nat.lt_of_le_of_lt e.le s.1, s.2⟩ ha hp⟩

theorem Step.push (h : Step C n 0 S x (b, o)) (hS : o.size ∈ S) (hm : m ≤ o.size + 1) : Step C n m S x (b, o.push 0) := by
  refine ⟨h.run.push, by show m ≤ (o.push 0).size; rw [Array.size_push]; exact hm, fun s ha hp i h1 h2 => ?_⟩
  have s2 := s.2
  dsimp only at h2 s2 ⊢
  rw [Array.size_push] at h2 s2
  by_cases e : i = o.size
  · exact .inr (e ▸ hS)
  · rw [push_get _ (by omega)]
    exact h.bnd ⟨s.1, by dsimp only; omega⟩ ha hp i h1 (by dsimp only; omega)

theorem Step.bind (k : Nat) (h : Step C n m (k :: S) x (b, o)) (hk : k < o.size) : Step C n m S x (b, o.set! k.toUInt32.toNat b.bytes.size.toUInt32) := by
  have r := (h.run.weak (B' := fun u => No u ∧ u.toNat ≠ k) (C' := fun u => C u ∨ u.toNat = k) (fun _ h => h.1) (fun _ h => .inl h)).bindN k hk
  refine ⟨r.weak (fun _ h => h.elim) (fun _ h => h), by show m ≤ (Array.set! _ _ _).size; rw [set_size]; exact h.lo, fun s ha hp i h1 h2 => ?_⟩
  have s2 := s.2
  dsimp only at h2 s2 ⊢
  rw [set_size] at h2 s2
  by_cases e : i = k
  · subst e
    refine .inl ?_
    have := r.bnd s ha hp i.toUInt32 (.inr (small_id (by omega)))
    dsimp only at this
    rw [small_id (n := i) (by omega)] at this ⊢
    exact this
  · rw [small_id (by omega), set_get_ne _ (Ne.symm e)]
    exact (h.bnd ⟨s.1, s2⟩ ha hp i h1 h2).imp id (fun h => (List.mem_cons.mp h).resolve_left e)

/-- A label bound right behind its last use. -/
theorem Step.label (h : Step C n m S x (b, o)) {b' : CodeBuf} (hC : ∀ t : UInt32, m ≤ t.toNat → C t)
    (e : Cnd C (o.size + 1) o.size.toUInt32 → Em C No (o.size + 1) b b') (g : Grew b b') : Step C n m S x (b', (o.push 0).set! o.size.toUInt32.toNat b'.bytes.size.toUInt32) := by
  have hlo := h.lo
  refine Step.wlog (h.run.buf.trans g.rise) ?_ ?_ (fun s => ?_)
  · show _ ≤ (Array.set! _ _ _).size
    rw [set_size, Array.size_push]; exact Nat.le_succ_of_le h.run.tab
  · show _ ≤ (Array.set! _ _ _).size
    rw [set_size, Array.size_push]; exact Nat.le_succ_of_le h.lo
  · have s2 := s.2
    dsimp only at s2 hlo
    rw [set_size, Array.size_push] at s2
    have hz := small_id (n := o.size) (by omega)
    have h' : Step C n 0 (o.size :: S) x (b, o) := ⟨h.run, Nat.zero_le _, fun s ha hp i h1 h2 => (h.bnd s ha hp i h1 h2).imp id (List.mem_cons_of_mem _)⟩
    refine Step.bind o.size (Step.emit (Step.push h' (List.mem_cons_self ..) (Nat.le_succ_of_le hlo)) (e { lt := by omega, ok := hC _ (by omega) }) (by rw [Array.size_push]; exact Nat.le_refl _)) (by rw [Array.size_push]; omega)

theorem Step.case (h : Step C n m S x p) (hC : ∀ t : UInt32, m ≤ t.toNat → C t) (tag : UInt8) (f : CodeBuf → CodeBuf) (l : UInt32)
    [hl : Jmp C m l] [hf : ∀ b, Em C No m b (f b)] : Step C n m S x (emitArm64ColdCase p tag f l) := by
  obtain ⟨b, o⟩ := p
  have hlo := h.lo
  dsimp only at hlo
  unfold emitArm64ColdCase
  refine Step.label h hC (fun c => ?_) (Grew.trans (Grew.trans (b := emitBcondToTarget (b.emitArm64Word _) _ _ _) (grew_bcond _ _ _ _ _) (hf _).toGrew) (grew_b _ _))
  haveI : Jmp C (o.size + 1) l := ⟨Nat.lt_of_lt_of_le hl.lt (by omega)⟩
  haveI : ∀ (a b : CodeBuf) [Em C No (o.size + 1) a b], Em C No (o.size + 1) a (f b) := fun a b g =>
    g.trans ((hf b).mono (fun _ _ h => h) (fun _ h => h) (by omega))
  infer_instance

section
variable (h : Step C n m S x p) (hC : ∀ t : UInt32, m ≤ t.toNat → C t)
include h hC

theorem step_alu64 (a b c : UInt32) [Jmp C m a] [Cnd C m b] [Cnd C m c] : Step C n m S x (emitArm64ColdAlu64Cases p a b c) := by
  unfold emitArm64ColdAlu64Cases
  dsimp only
  repeat (refine Step.case ?_ hC _ _ _)
  exact h

theorem step_alu32 (a b c : UInt32) [Jmp C m a] [Cnd C m b] [Cnd C m c] : Step C n m S x (emitArm64ColdAlu32Cases p a b c) := by
  unfold emitArm64ColdAlu32Cases
  dsimp only
  repeat (refine Step.case ?_ hC _ _ _)
  exact h

theorem step_mem (a b c d e f : UInt32) [Jmp C m a] [Jmp C m b] [Jmp C m c] [Cnd C m d] [Jmp C m e] [Jmp C m f] : Step C n m S x (emitArm64ColdMemAndEndianCases p a b c d e f) := by
  unfold emitArm64ColdMemAndEndianCases
  dsimp only
  repeat (refine Step.case ?_ hC _ _ _)
  exact h

theorem step_jcc (w : Bool) (a b : UInt32) [ha : Cnd C m a] [hb : Jmp C m b] : Step C n m S x (emitArm64ColdJccDispatch p w a b) := by
  obtain ⟨c, o⟩ := p
  have fold : ∀ (f : Cur → UInt8 × BitVec 4 → Cur), (∀ q y, Step C n m S x q → Step C n m S x (f q y)) → ∀ (l : List (UInt8 × BitVec 4)) (q : Cur),
      Step C n m S x q → Step C n m S x (emitBToTarget (l.foldl f q).1 b, (l.foldl f q).2) := by
    intro f hf l
    induction l with
    | nil => exact fun q h => Step.emit (b := q.1) (N := m) h (inferInstanceAs (Em C No m q.1 (emitBToTarget q.1 b))) h.lo
    | cons y l ih => exact fun q h => ih _ (hf _ _ h)
  unfold emitArm64ColdJccDispatch
  dsimp only
  have up : ∀ {o : Array UInt32}, m ≤ o.size → Cnd C (o.size + 1) a ∧ Jmp C (o.size + 1) b := fun h =>
    ⟨{ lt := Nat.lt_of_lt_of_le ha.lt (by omega), ok := ha.ok }, ⟨Nat.lt_of_lt_of_le hb.lt (by omega)⟩⟩
  refine fold _ (fun q y hq => ?_) _ _ ?_
  · obtain ⟨q1, q2⟩ := q
    obtain ⟨y1, y2⟩ := y
    obtain ⟨u1, u2⟩ := up hq.lo
    exact Step.label hq hC (fun _ => by dsimp only; infer_instance) (by dsimp only; infer_instance)
  · obtain ⟨u1, u2⟩ := up h.lo
    exact Step.label h hC (fun _ => by infer_instance) (by infer_instance)
end

/-- A label bound behind what `J` emits. -/
theorem Step.over (h : Step C n m S x (b, o)) {b' : CodeBuf} (hC : ∀ t : UInt32, m ≤ t.toNat → C t)
    (e : Cnd C (o.size + 1) o.size.toUInt32 → Em C No (o.size + 1) b b') (g : Grew b b') {J : Cur → Cur} (hk : ∀ p, Keeps 0 p (J p))
    (hJ : ∀ S p, Step C n m S x p → Step C n m S x (J p)) :
    Step C n m S x ((J (b', o.push 0)).1, (J (b', o.push 0)).2.set! o.size.toUInt32.toNat (J (b', o.push 0)).1.bytes.size.toUInt32) := by
  have hlo := h.lo
  have k := hk (b', o.push 0)
  have z := k.offs.size
  dsimp only at z hlo
  rw [Array.size_push] at z
  refine Step.wlog ((h.run.buf.trans g.rise).trans k.buf.rise) ?_ ?_ (fun s => ?_)
  · show _ ≤ (Array.set! _ _ _).size
    rw [set_size]; have := h.run.tab; dsimp only at this; omega
  · show _ ≤ (Array.set! _ _ _).size
    rw [set_size]; omega
  · have s2 := s.2
    dsimp only at s2
    rw [set_size] at s2
    have hz := small_id (n := o.size) (by omega)
    have h' : Step C n 0 (o.size :: S) x (b, o) := ⟨h.run, Nat.zero_le _, fun s ha hp i h1 h2 => (h.bnd s ha hp i h1 h2).imp id (List.mem_cons_of_mem _)⟩
    exact Step.bind o.size (hJ _ _ (Step.emit (Step.push h' (List.mem_cons_self ..) (Nat.le_succ_of_le hlo)) (e { lt := by omega, ok := hC _ (by omega) }) (by rw [Array.size_push]; exact Nat.le_refl _))) (by omega)

section
variable {T : UInt32 → Prop} {N : Nat} {a b : CodeBuf} [g : Em C T N a b]
include g
instance (v : Version) (c : AgaveConfig) : Em C T N a (emitArm64MidCallPush b v c) := by unfold emitArm64MidCallPush; em
instance (f : Bool) : Em C T N a (emitArm64RefreshFrameTop f b) := by unfold emitArm64RefreshFrameTop; em
end

attribute [local irreducible] emitArm64ColdJccDispatch emitArm64ColdCase in
theorem step_mid (h : Step C n m S x p) (hC : ∀ t : UInt32, m ≤ t.toNat → C t) (mc : Arm64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 l9 : UInt32)
    [c1 : Cnd C m l1] [c2 : Jmp C m l2] [c3 : Jmp C m l3] [c4 : Jmp C m l4] [c5 : Cnd C m l5] [c6 : Cnd C m l6] [c7 : Cnd C m l7] [c8 : Cnd C m l8] [c9 : Cnd C m l9]
    [j1 : Jmp C m mc.helperSyscall] [j2 : Jmp C m mc.helperCalleeRet] :
    Step C n m S x (emitArm64ColdMidCases p mc l1 l2 l3 l4 l5 l6 l7 l8 l9) := by
  unfold emitArm64ColdMidCases
  dsimp (config := {zeta := false}) only
  extract_lets md dc s1 s2 q1 n1 o1 b1 b2 s3 b3 o3 o4 n2 o5 b5 b6 s4 b7 o7 o8 s5 s6 s7 s8 b9
  haveI hdc : ∀ (a b : CodeBuf) [Em C No m a b], Em C No m a (dc b) := fun a b _ => by dsimp only [dc]; infer_instance
  have k2 : Step C n m S x s2 := Step.case (Step.case h hC _ _ _) hC _ _ _
  clear_value dc
  have k3 : Step C n m S x ((emitArm64ColdJccDispatch (b1, n1) false l1 l2).1, b2) :=
    Step.over (b := s2.1) (o := s2.2) k2 hC (J := fun p => emitArm64ColdJccDispatch p false l1 l2) (fun _ => by infer_instance) (grew_bcond _ _ _ _ _) (fun p => keeps_jcc (.refl _ _) _ _ _)
      (fun _ _ h => step_jcc h hC _ _ _)
  have k5 : Step C n m S x o5 :=
    Step.over (b := (emitArm64ColdJccDispatch (b1, n1) false l1 l2).1) (o := b2) k3 hC (J := fun p => emitArm64ColdJccDispatch p true l1 l2) (fun _ => by infer_instance) (grew_bcond _ _ _ _ _) (fun p => keeps_jcc (.refl _ _) _ _ _)
      (fun _ _ h => step_jcc h hC _ _ _)
  have k6 : Step C n m S x b5 := Step.case (hf := fun b => by (try dsimp only); infer_instance) k5 hC _ _ _
  have k7 : Step C n m S x b6 := by
    dsimp only [b6]
    split
    · exact Step.case (hf := fun b => by (try dsimp only); infer_instance) k6 hC _ _ _
    · exact k6
  have k8 : Step C n m S x s4 := Step.case (hf := fun b => by (try dsimp only); infer_instance) k7 hC _ _ _
  have lo : m ≤ s4.2.size := k8.lo
  haveI : Cnd C (s4.2.size + 1) l5 := { lt := Nat.lt_of_lt_of_le c5.lt (by omega), ok := c5.ok }
  haveI : Jmp C (s4.2.size + 1) mc.helperCalleeRet := ⟨Nat.lt_of_lt_of_le j2.lt (by omega)⟩
  refine Step.label (b := s4.1) (o := s4.2) k8 hC (fun _ => ?_) ?_
  all_goals
    dsimp only [b9, s8, s7, s6, s5, o8]
    infer_instance

/-! ## The whole stepper -/

theorem Step.push' (h : Step C n m S x (b, o)) (hS : o.size ∈ S) : Step C n m S x (b, o.push 0) := by
  have r := Step.push (m := 0) ⟨h.run, Nat.zero_le _, h.bnd⟩ hS (Nat.zero_le _)
  exact ⟨r.run, by show m ≤ (o.push 0).size; rw [Array.size_push]; exact Nat.le_succ_of_le h.lo, r.bnd⟩

/-- What was bound is not owed. -/
theorem Step.done {y : Cur} {Q : Fixup → Prop} (h : Step C n m S x y) (hC : ∀ t, C t → n ≤ t.toNat ∧ t.toNat ∉ S) : Run No No Q x y where
  buf := h.run.buf
  tab := h.run.tab
  off := h.run.off
  fix hs ha hp f hf := by
    rcases h.run.fix hs ha hp f hf with h' | ⟨p1, p2, p3, p4⟩
    · exact .inl h'
    · refine .inr ⟨p1, p2, p3, p4.imp (Nat.le_refl _) (fun h' => .inr ?_) False.elim⟩
      rcases h' with h' | h'
      · exact (h.bnd hs ha hp _ (hC _ h').1 p4.1).resolve_right (hC _ h').2
      · exact h'
  bnd _ _ _ _ h := h.elim

class Le (a b : Nat) : Prop where le : a ≤ b

instance (n : Nat) : Le n n := ⟨Nat.le_refl n⟩

/-- Peel the last binding with the code behind it. -/
macro "peel" N:term : tactic => `(tactic| refine Step.emit (N := $N) (Step.bind _ ?_ (by (try simp only [Array.size_push, set_size]); omega)) (by (try dsimp only); infer_instance) (by (try simp only [Array.size_push, set_size]); omega))

/-- The same, across two allocations. -/
macro "peel2" N:term : tactic => `(tactic| refine Step.emit (N := $N) (Step.push' (Step.push' (Step.bind _ ?_ (by (try simp only [Array.size_push, set_size]); omega)) (by simp [set_size])) (by simp [set_size, Array.size_push]))
  (by (try dsimp only); infer_instance) (by (try simp only [Array.size_push, set_size]); omega))

/-- The stepper allocates 28 labels first. -/
theorem core_room (b : CodeBuf) (o : Array UInt32) (t1 t2 t3 t4 t5 t6 : UInt32) (mc : Option Arm64ColdMidConfig) (d : Nat) (fx : Bool) :
    o.size + 28 ≤ (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 mc d fx).2.size := by
  have cases (p : Cur) (a1 a2 a3 b1 b2 b3 c1 c2 c3 c4 c5 c6 : UInt32) : p.2.size ≤ (emitArm64ColdMemAndEndianCases (emitArm64ColdAlu32Cases (emitArm64ColdAlu64Cases p a1 a2 a3) b1 b2 b3) c1 c2 c3 c4 c5 c6).2.size :=
    (keeps_mem (X := 0) (keeps_alu32 (keeps_alu64 (.refl _ p) _ _ _) _ _ _) _ _ _ _ _ _).offs.size
  have mid (p : Cur) (mc : Arm64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 l9 : UInt32) : p.2.size ≤ (emitArm64ColdMidCases p mc l1 l2 l3 l4 l5 l6 l7 l8 l9).2.size :=
    (keeps_mid (X := 0) (.refl _ p) mc _ _ _ _ _ _ _ _ _).offs.size
  unfold emitArm64ColdStepperCore
  dsimp only
  cases mc with
  | none =>
    dsimp only
    simp only [Array.size_push, set_size]
    refine Nat.le_trans ?_ (cases _ _ _ _ _ _ _ _ _ _ _ _ _)
    simp only [Array.size_push, set_size]; omega
  | some mc =>
    dsimp only
    simp only [Array.size_push, set_size]
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_trans (cases _ _ _ _ _ _ _ _ _ _ _ _ _) (mid _ mc _ _ _ _ _ _ _ _ _)) (Nat.le_add_right _ 4))
    simp only [Array.size_push, set_size]; omega

set_option maxHeartbeats 3000000 in
theorem step_core (b : CodeBuf) (o : Array UInt32) (t1 t2 t3 t4 t5 t6 : UInt32) (d : Nat) (fx : Bool) {Q : Fixup → Prop}
    (ht : ∀ t ∈ [t1, t2, t3, t4, t5, t6], t.toNat < o.size) :
    Run No No Q (b, o) (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 none d fx) := by
  have K := keeps_core_any 0 b o t1 t2 t3 t4 t5 t6 none d fx
  have big : o.size + 28 ≤ (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 none d fx).2.size := core_room ..
  let S0 : List Nat := [o.size + 15, o.size + 16, o.size + 17, o.size + 18, o.size + 19, o.size + 20, o.size + 21, o.size + 22, o.size + 23, o.size + 24]
  let C : UInt32 → Prop := fun t => o.size ≤ t.toNat ∧ t.toNat ∉ S0
  refine Step.done (C := C) (n := o.size) (m := o.size + 28) (S := S0) (Step.wlog K.buf.rise K.offs.size big fun s => ?_) (fun _ h => h)
  have h32 : o.size + 28 < 2 ^ 32 := Nat.lt_of_le_of_lt big s.2
  clear K big s
  have L : ∀ {N : Nat} [h : Le (o.size + 28) N] (k : Nat), k < 28 → o.size + k ∉ S0 → Cnd C N (o.size + k).toUInt32 := fun {N h} k hk hn => by
    have e := small_id (n := o.size + k) (by omega)
    exact { lt := by rw [e]; have := h.le; omega, ok := ⟨by rw [e]; omega, by rw [e]; exact hn⟩ }
  haveI le0 : Le (o.size + 28) (o.size + 28) := ⟨Nat.le_refl _⟩
  haveI l0 : ∀ N [Le (o.size + 28) N], Cnd C N o.size.toUInt32 := fun N _ => L 0 (by omega) (by simp [S0])
  haveI l1 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 1).toUInt32 := fun N _ => L 1 (by omega) (by simp [S0])
  haveI l2 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 2).toUInt32 := fun N _ => L 2 (by omega) (by simp [S0])
  haveI l3 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 3).toUInt32 := fun N _ => L 3 (by omega) (by simp [S0])
  haveI l4 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 4).toUInt32 := fun N _ => L 4 (by omega) (by simp [S0])
  haveI l5 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 5).toUInt32 := fun N _ => L 5 (by omega) (by simp [S0])
  haveI l6 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 6).toUInt32 := fun N _ => L 6 (by omega) (by simp [S0])
  haveI l7 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 7).toUInt32 := fun N _ => L 7 (by omega) (by simp [S0])
  haveI l8 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 8).toUInt32 := fun N _ => L 8 (by omega) (by simp [S0])
  haveI l9 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 9).toUInt32 := fun N _ => L 9 (by omega) (by simp [S0])
  haveI l10 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 10).toUInt32 := fun N _ => L 10 (by omega) (by simp [S0])
  haveI l11 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 11).toUInt32 := fun N _ => L 11 (by omega) (by simp [S0])
  haveI l12 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 12).toUInt32 := fun N _ => L 12 (by omega) (by simp [S0])
  haveI l13 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 13).toUInt32 := fun N _ => L 13 (by omega) (by simp [S0])
  haveI l14 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 14).toUInt32 := fun N _ => L 14 (by omega) (by simp [S0])
  haveI l25 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 25).toUInt32 := fun N _ => L 25 (by omega) (by simp [S0])
  haveI l26 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 26).toUInt32 := fun N _ => L 26 (by omega) (by simp [S0])
  haveI l27 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 27).toUInt32 := fun N _ => L 27 (by omega) (by simp [S0])
  haveI j0 : ∀ N [Le (o.size + 28) N], Jmp C N t1 := fun N h => ⟨by have := ht t1 (by simp); have := h.le; omega⟩
  haveI j1 : ∀ N [Le (o.size + 28) N], Jmp C N t2 := fun N h => ⟨by have := ht t2 (by simp); have := h.le; omega⟩
  haveI j2 : ∀ N [Le (o.size + 28) N], Jmp C N t3 := fun N h => ⟨by have := ht t3 (by simp); have := h.le; omega⟩
  haveI j3 : ∀ N [Le (o.size + 28) N], Jmp C N t4 := fun N h => ⟨by have := ht t4 (by simp); have := h.le; omega⟩
  haveI j4 : ∀ N [Le (o.size + 28) N], Jmp C N t5 := fun N h => ⟨by have := ht t5 (by simp); have := h.le; omega⟩
  haveI j5 : ∀ N [Le (o.size + 28) N], Jmp C N t6 := fun N h => ⟨by have := ht t6 (by simp); have := h.le; omega⟩
  have hC : ∀ t : UInt32, o.size + 28 ≤ t.toNat → C t := fun t h => ⟨by omega, by simp only [S0, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega⟩
  clear_value C
  unfold emitArm64ColdStepperCore
  dsimp only
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Array.size_push, Nat.add_assoc, Nat.reduceAdd]
  generalize hA : emitArm64ColdMemAndEndianCases _ _ _ _ _ _ _ = M
  have hF : Step C o.size (o.size + 28) [o.size + 6, o.size + 7, o.size + 8, o.size + 27, o.size + 9, o.size + 10, o.size + 11, o.size + 12, o.size + 13, o.size + 14, o.size + 15, o.size + 16, o.size + 17, o.size + 18, o.size + 19, o.size + 20, o.size + 21, o.size + 22, o.size + 23, o.size + 24] (b, o) M := by
    rw [← hA]
    clear hA
    refine step_mem ?_ hC _ _ _ _ _ _
    refine step_alu32 ?_ hC _ _ _
    refine step_alu64 ?_ hC _ _ _
    iterate 8 (peel (o.size + 28))
    refine Step.emit (N := o.size + 28) (b := b) ?_ (by infer_instance) (by simp only [Array.size_push]; omega)
    refine Step.push (m := o.size + 28) ?_ (by simp [Array.size_push]) (by simp only [Array.size_push]; omega)
    iterate 27 (refine Step.push (m := 0) ?_ (by simp [Array.size_push]) (Nat.zero_le _))
    exact Step.refl (b, o)
  have hr := hF.lo
  clear hA
  iterate 10 (peel (o.size + 28))
  exact Step.emit (N := o.size + 28) (b := M.1) (o := M.2) hF inferInstance hF.lo

set_option maxHeartbeats 6000000 in
attribute [local irreducible] emitArm64ColdMidCases emitArm64ColdMemAndEndianCases emitArm64ColdAlu32Cases emitArm64ColdAlu64Cases Array.set! Array.push in
theorem step_core_mid (b : CodeBuf) (o : Array UInt32) (t1 t2 t3 t4 t5 t6 : UInt32) (mc : Arm64ColdMidConfig) (d : Nat) (fx : Bool) {Q : Fixup → Prop}
    (ht : ∀ t ∈ [t1, t2, t3, t4, t5, t6, mc.helperResolvePc, mc.helperCalleeRet, mc.helperSyscall, mc.epOk, mc.epCallDepth, mc.epInvalidCall, mc.epOverrun, mc.epSyscallAbort], t.toNat < o.size) :
    Run No No Q (b, o) (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 (some mc) d fx) := by
  have K := keeps_core_any 0 b o t1 t2 t3 t4 t5 t6 (some mc) d fx
  have big : o.size + 28 ≤ (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 (some mc) d fx).2.size := core_room ..
  let S0 : List Nat := []
  let C : UInt32 → Prop := fun t => o.size ≤ t.toNat ∧ t.toNat ∉ S0
  refine Step.done (C := C) (n := o.size) (m := o.size + 28) (S := S0) (Step.wlog K.buf.rise K.offs.size big fun s => ?_) (fun _ h => h)
  have h32 : o.size + 28 < 2 ^ 32 := Nat.lt_of_le_of_lt big s.2
  clear K big; replace s := s.2
  have L : ∀ {N : Nat} [h : Le (o.size + 28) N] (k : Nat), k < 28 → Cnd C N (o.size + k).toUInt32 := fun {N h} k hk  => by
    have e := small_id (n := o.size + k) (by omega)
    exact { lt := by rw [e]; have := h.le; omega, ok := ⟨by rw [e]; omega, by rw [e]; simp [S0]⟩ }
  haveI le0 : Le (o.size + 28) (o.size + 28) := ⟨Nat.le_refl _⟩
  haveI l0 : ∀ N [Le (o.size + 28) N], Cnd C N o.size.toUInt32 := fun N _ => L 0 (by omega)
  haveI l1 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 1).toUInt32 := fun N _ => L 1 (by omega)
  haveI l2 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 2).toUInt32 := fun N _ => L 2 (by omega)
  haveI l3 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 3).toUInt32 := fun N _ => L 3 (by omega)
  haveI l4 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 4).toUInt32 := fun N _ => L 4 (by omega)
  haveI l5 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 5).toUInt32 := fun N _ => L 5 (by omega)
  haveI l6 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 6).toUInt32 := fun N _ => L 6 (by omega)
  haveI l7 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 7).toUInt32 := fun N _ => L 7 (by omega)
  haveI l8 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 8).toUInt32 := fun N _ => L 8 (by omega)
  haveI l9 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 9).toUInt32 := fun N _ => L 9 (by omega)
  haveI l10 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 10).toUInt32 := fun N _ => L 10 (by omega)
  haveI l11 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 11).toUInt32 := fun N _ => L 11 (by omega)
  haveI l12 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 12).toUInt32 := fun N _ => L 12 (by omega)
  haveI l13 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 13).toUInt32 := fun N _ => L 13 (by omega)
  haveI l14 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 14).toUInt32 := fun N _ => L 14 (by omega)
  haveI l15 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 15).toUInt32 := fun N _ => L 15 (by omega)
  haveI l16 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 16).toUInt32 := fun N _ => L 16 (by omega)
  haveI l17 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 17).toUInt32 := fun N _ => L 17 (by omega)
  haveI l18 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 18).toUInt32 := fun N _ => L 18 (by omega)
  haveI l19 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 19).toUInt32 := fun N _ => L 19 (by omega)
  haveI l20 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 20).toUInt32 := fun N _ => L 20 (by omega)
  haveI l21 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 21).toUInt32 := fun N _ => L 21 (by omega)
  haveI l22 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 22).toUInt32 := fun N _ => L 22 (by omega)
  haveI l23 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 23).toUInt32 := fun N _ => L 23 (by omega)
  haveI l24 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 24).toUInt32 := fun N _ => L 24 (by omega)
  haveI l25 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 25).toUInt32 := fun N _ => L 25 (by omega)
  haveI l26 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 26).toUInt32 := fun N _ => L 26 (by omega)
  haveI l27 : ∀ N [Le (o.size + 28) N], Cnd C N (o.size + 27).toUInt32 := fun N _ => L 27 (by omega)
  haveI j0 : ∀ N [Le (o.size + 28) N], Jmp C N t1 := fun N h => ⟨by have := ht t1 (by simp); have := h.le; omega⟩
  haveI j1 : ∀ N [Le (o.size + 28) N], Jmp C N t2 := fun N h => ⟨by have := ht t2 (by simp); have := h.le; omega⟩
  haveI j2 : ∀ N [Le (o.size + 28) N], Jmp C N t3 := fun N h => ⟨by have := ht t3 (by simp); have := h.le; omega⟩
  haveI j3 : ∀ N [Le (o.size + 28) N], Jmp C N t4 := fun N h => ⟨by have := ht t4 (by simp); have := h.le; omega⟩
  haveI j4 : ∀ N [Le (o.size + 28) N], Jmp C N t5 := fun N h => ⟨by have := ht t5 (by simp); have := h.le; omega⟩
  haveI j5 : ∀ N [Le (o.size + 28) N], Jmp C N t6 := fun N h => ⟨by have := ht t6 (by simp); have := h.le; omega⟩
  haveI j6 : ∀ N [Le (o.size + 28) N], Jmp C N mc.helperResolvePc := fun N h => ⟨by have := ht mc.helperResolvePc (by simp); have := h.le; omega⟩
  haveI j7 : ∀ N [Le (o.size + 28) N], Jmp C N mc.helperCalleeRet := fun N h => ⟨by have := ht mc.helperCalleeRet (by simp); have := h.le; omega⟩
  haveI j8 : ∀ N [Le (o.size + 28) N], Jmp C N mc.helperSyscall := fun N h => ⟨by have := ht mc.helperSyscall (by simp); have := h.le; omega⟩
  haveI j9 : ∀ N [Le (o.size + 28) N], Jmp C N mc.epOk := fun N h => ⟨by have := ht mc.epOk (by simp); have := h.le; omega⟩
  haveI j10 : ∀ N [Le (o.size + 28) N], Jmp C N mc.epCallDepth := fun N h => ⟨by have := ht mc.epCallDepth (by simp); have := h.le; omega⟩
  haveI j11 : ∀ N [Le (o.size + 28) N], Jmp C N mc.epInvalidCall := fun N h => ⟨by have := ht mc.epInvalidCall (by simp); have := h.le; omega⟩
  haveI j12 : ∀ N [Le (o.size + 28) N], Jmp C N mc.epOverrun := fun N h => ⟨by have := ht mc.epOverrun (by simp); have := h.le; omega⟩
  haveI j13 : ∀ N [Le (o.size + 28) N], Jmp C N mc.epSyscallAbort := fun N h => ⟨by have := ht mc.epSyscallAbort (by simp); have := h.le; omega⟩
  have hC : ∀ t : UInt32, o.size + 28 ≤ t.toNat → C t := fun t h => ⟨by omega, by simp [S0]⟩
  clear_value C
  unfold emitArm64ColdStepperCore at s ⊢
  dsimp only at s ⊢
  simp only [Option.isSome_some, ite_true, Array.size_push, Nat.add_assoc, Nat.reduceAdd] at s ⊢
  generalize hA : emitArm64ColdMidCases _ mc _ _ _ _ _ _ _ _ _ = M at s ⊢
  have hF : Step C o.size (o.size + 28) [o.size + 6, o.size + 7, o.size + 8, o.size + 27, o.size + 9, o.size + 10, o.size + 11, o.size + 12, o.size + 13, o.size + 14, o.size + 16, o.size + 17, o.size + 15, o.size + 18, o.size + 19, o.size + 20, o.size + 21, o.size + 22, o.size + 23, o.size + 24] (b, o) M := by
    rw [← hA]
    clear hA
    refine step_mid ?_ hC mc _ _ _ _ _ _ _ _ _
    refine step_mem ?_ hC _ _ _ _ _ _
    refine step_alu32 ?_ hC _ _ _
    refine step_alu64 ?_ hC _ _ _
    iterate 8 (peel (o.size + 28))
    refine Step.emit (N := o.size + 28) (b := b) ?_ (by infer_instance) (by simp only [Array.size_push]; omega)
    refine Step.push (m := o.size + 28) ?_ (by simp [Array.size_push]) (by simp only [Array.size_push]; omega)
    iterate 27 (refine Step.push (m := 0) ?_ (by simp [Array.size_push]) (Nat.zero_le _))
    exact Step.refl (b, o)
  have hr := hF.lo
  clear hA
  simp only [Array.size_push, set_size, Nat.add_assoc, Nat.reduceAdd] at s ⊢
  have hG : Step C o.size (o.size + 28) [o.size + 6, o.size + 7, o.size + 8, o.size + 27, o.size + 9, o.size + 10, o.size + 11, o.size + 12, o.size + 13, o.size + 14, o.size + 16, o.size + 17, o.size + 15, M.2.size, M.2.size + 1, o.size + 18, o.size + 19, M.2.size + 3, M.2.size + 2, o.size + 20, o.size + 21, o.size + 22, o.size + 23, o.size + 24] (b, o) M := ⟨hF.run, hF.lo, fun s ha hp i h1 h2 => (hF.bnd s ha hp i h1 h2).imp id (fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)⟩
  clear hF
  haveI le2 : Le (o.size + 28) (M.2.size + 2) := ⟨by omega⟩
  haveI le4 : Le (o.size + 28) (M.2.size + 4) := ⟨by omega⟩
  have V : ∀ k N, k < 4 → M.2.size + k < N → Cnd C N (M.2.size + k).toUInt32 := fun k N hk hN => by
    have e := small_id (n := M.2.size + k) (by omega)
    exact { lt := by rw [e]; exact hN, ok := hC _ (by rw [e]; omega) }
  haveI v0 : Cnd C (M.2.size + 2) M.2.size.toUInt32 := V 0 _ (by omega) (by omega)
  haveI v1 : Cnd C (M.2.size + 2) (M.2.size + 1).toUInt32 := V 1 _ (by omega) (by omega)
  haveI v2 : Cnd C (M.2.size + 4) (M.2.size + 2).toUInt32 := V 2 _ (by omega) (by omega)
  haveI v3 : Cnd C (M.2.size + 4) (M.2.size + 3).toUInt32 := V 3 _ (by omega) (by omega)
  iterate 5 (peel (o.size + 28))
  iterate 2 (peel (o.size + 28))
  peel2 (M.2.size + 4)
  iterate 2 (peel (o.size + 28))
  peel (M.2.size + 2)
  peel2 (M.2.size + 2)
  iterate 12 (peel (o.size + 28))
  exact Step.emit (N := o.size + 28) (b := M.1) (o := M.2) hG inferInstance hG.lo

#trjitt_verify_axioms step_alu64
#trjitt_verify_axioms step_alu32
#trjitt_verify_axioms step_mem
#trjitt_verify_axioms step_jcc
#trjitt_verify_axioms step_mid
#trjitt_verify_axioms step_core
#trjitt_verify_axioms step_core_mid

end Trjitt.Backend.Arm64Driver
