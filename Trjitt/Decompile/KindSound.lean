-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindDirect

/-!
# What an accepted graph is worth

`certifyKind_sound`: on any memory of the right shape, where an accepted graph gives an answer, the program run from its entry gives
that answer: the same value, the same units, and the same bytes in every region but the stack and the heap. A miss promises nothing.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims}

/-! ## A tree -/

/-- `k` steps of the machine. -/
inductive Steps (P : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → VmState → Prop
  | nil (p) : Steps P sys 0 p p
  | cons {k p q r} : stepInsn P sys p = .cont q → Steps P sys k q r → Steps P sys (k + 1) p r

theorem Steps.trans {j k : Nat} {p q r : VmState} (h : Steps P sys j p q) (g : Steps P sys k q r) : Steps P sys (j + k) p r := by
  induction h with
  | nil => simpa using g
  | cons h _ ih => rw [Nat.add_right_comm]; exact .cons h (ih g)

theorem Steps.run {k n : Nat} {p q : VmState} (h : Steps P sys k p q) : runFuel P sys (k + n) p = runFuel P sys n q := by
  induction h with
  | nil => simp
  | cons h _ ih => rw [Nat.add_right_comm, runFuel, h]; exact ih

/-- The machine comes from one state to the other. -/
def Reach (P : VerifiedProgram) (sys : SyscallHandler) (p q : VmState) : Prop := ∃ k, Steps P sys k p q

theorem Reach.refl (p : VmState) : Reach P sys p p := ⟨0, .nil p⟩
theorem Reach.cons {p q r : VmState} (h : stepInsn P sys p = .cont q) : Reach P sys q r → Reach P sys p r := fun ⟨k, g⟩ => ⟨k + 1, .cons h g⟩
theorem Reach.trans {p q r : VmState} : Reach P sys p q → Reach P sys q r → Reach P sys p r := fun ⟨_, h⟩ ⟨_, g⟩ => ⟨_, Steps.trans h g⟩

/-- `k` less, in 64 bits. -/
def less (u : UInt64) (k : Nat) : UInt64 := u - UInt64.ofNat k

theorem sub_two (u a b : UInt64) : u - a - b = u - (a + b) := by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega
theorem sub_one' (u : UInt64) : u + (0 - 1) = u - 1 := by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, UInt64.toBitVec_ofNat]; bv_omega

theorem less_zero (u : UInt64) : less u 0 = u := by simp [less]
theorem less_less (u : UInt64) (j k : Nat) : less (less u j) k = less u (j + k) := by
  simp only [less, UInt64.ofNat_add, sub_two]
theorem less_succ (u : UInt64) (k : Nat) : less u (k + 1) = less (u + (0 - 1)) k := by
  rw [Nat.add_comm, ← less_less, sub_one']; rfl
theorem less_charge (u : UInt64) (k : Nat) : less u (k + charge) = less (u + (0 - 11)) k := by
  have e : less u charge = u + (0 - 11) := by
    show u - 11 = u + (0 - 11)
    apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, UInt64.toBitVec_ofNat]; bv_omega
  rw [Nat.add_comm, ← less_less, e]
theorem less_toNat (u : UInt64) (k : Nat) (h : k < 2 ^ 64) : (less u k).toNat = (u.toNat + (2 ^ 64 - k)) % 2 ^ 64 := by
  have : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' h
  rw [less, UInt64.toNat_sub, this, Nat.add_comm]

/-- The units a tree's result names: `k` less than at its start. -/
def Units (A : Array KSt) (u : UInt64) (k : Nat) : Res → Prop
  | .jump j ρ' _ => ∃ (τ : KSt) (v : Vl), A[j]? = some τ ∧ ρ'.size = τ.n ∧ τ.units = some v ∧ v.ok ρ'.size = true ∧ v.ev ρ' = less u k
  | .done _ v _ => 0 < k ∧ v = less u k
  | .call _ _ v _ _ _ _ => 0 < k ∧ v = less u k

/-- The return data is as it was. -/
def SameData (p q : VmState) : Prop := q.returnData = p.returnData ∧ q.returnProgramId = p.returnProgramId

/-- What the program does while the graph runs a tree, for `k` units. The last instruction is the call or the exit. -/
def Does (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (C : CallSpec) (A : Array KSt) (p : VmState) (k : Nat) : Res → Prop
  | .jump j ρ' m' => ∃ q, Reach P sys p q ∧ q.cu.toInt = p.cu.toInt - k ∧ SameData p q ∧ ∀ τ, A[j]? = some τ → KRel L τ ρ' m' q
  | .done r _ m' => ∃ q z, Reach P sys p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = r ∧ z.cu.toInt = p.cu.toInt - k ∧ SameData p z ∧ World L z.mem ∧ MemRel (OwnAddr L) z.mem m'
  | .call h rs v j args ρ' m' => ∃ q σ regs u, Reach P sys p q ∧ 0 < q.cu ∧ q.cu.toInt = p.cu.toInt - (k - 1 : Nat) ∧ SameData p q ∧ KRel L σ ρ' m' q ∧
      callOk P C A σ (.call h regs u j args) = true ∧ rs = regs.map (·.ev ρ') ∧ v = u.ev ρ'

/-- Not a jump: then the last instruction is counted. -/
def Res.ends : Res → Prop
  | .jump .. => False
  | _ => True

/-- An instruction that takes `c` units, in front. -/
theorem Does.cons {C : CallSpec} {A : Array KSt} {p q : VmState} {k c : Nat} (h : stepInsn P sys p = .cont q) (hcu : q.cu.toInt = p.cu.toInt - c) (hd : SameData p q) :
    ∀ {res : Res}, (res.ends → 0 < k) → Does P sys L C A q k res → Does P sys L C A p (k + c) res := by
  have tr : ∀ {z}, SameData q z → SameData p z := fun h => ⟨h.1.trans hd.1, h.2.trans hd.2⟩
  intro res
  cases res with
  | jump j ρ' m' =>
    rintro - ⟨z, h1, h2, h3, h4⟩
    exact ⟨z, .cons h h1, by omega, tr h3, h4⟩
  | done r v m' =>
    rintro hk ⟨z, w, h1, h2, h3, h4, h5, h6⟩
    exact ⟨z, w, .cons h h1, h2, h3, by omega, tr h5, h6⟩
  | call x rs v j args ρ' m' =>
    rintro hk ⟨z, σ, regs, u, h1, h2, h3, h4, h5⟩
    have := hk trivial
    exact ⟨z, σ, regs, u, .cons h h1, h2, by omega, tr h4, h5⟩

theorem kstep_notcall {σ : KSt} {t : GTree} {nxt : Next} (h : kstep P L σ t = some nxt) (x : UInt32) : P.insns[σ.pc]! ≠ some (.callSyscall x) := by
  intro e
  unfold kstep at h
  split at h
  · cases h
  · rw [e] at h; cases h

/-- Only a system call touches the return data. -/
theorem step_data {p q : VmState} (h : stepInsn P sys p = .cont q) (hi : ∀ x, P.insns[p.pc]! ≠ some (.callSyscall x)) : SameData p q := by
  unfold stepInsn at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i i hp
    dsimp only at h
    cases i <;> dsimp only at h <;>
      first
      | exact absurd hp (hi _)
      | (cases h; exact ⟨rfl, rfl⟩)
      | (repeat' split at h) <;> first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)

set_option maxRecDepth 4000 in
/-- **A tree**: the program follows it to its end. -/
theorem tracks_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C) {A : Array KSt} (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true)
    {n : Nat} {σ : KSt} {t : GTree} (h : Tracks P L C A n σ t) : ∀ {ρ : Vals} {m : GuestMem} {res : Res} {v : Vl}, gtree P.version t ρ m = some res → ρ.size = σ.n →
      σ.units = some v → v.ok ρ.size = true → ∃ k, k ≤ n ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res := by
  -- one instruction, and what comes behind it
  have one : ∀ {n : Nat} {σ σ' : KSt} {t t'' : GTree}, (∀ x, P.insns[σ.pc]! ≠ some (.callSyscall x)) → (∀ {ρ : Vals} {m : GuestMem} {res : Res} {v : Vl}, gtree P.version t'' ρ m = some res →
        ρ.size = σ'.n → σ'.units = some v → v.ok ρ.size = true → ∃ k, k ≤ n ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L σ' ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res) →
      ∀ {ρ : Vals} {m : GuestMem} {res : Res} {v : Vl}, Follow P sys L σ σ' t t'' ρ m → gtree P.version t ρ m = some res → σ.units = some v → v.ok ρ.size = true →
      ∃ k, k ≤ n + 1 ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res := by
    intro n σ σ' t t'' hns ih ρ m res v ⟨ρ', m', f1, f2, f3, _, _, f4⟩ ht hv hu
    obtain ⟨v', u0, u1, u2⟩ := f3 v hv hu
    obtain ⟨k, h1, h2, h3⟩ := ih (f1.symm.trans ht) f2 u0 u1
    rw [u2] at h2
    have hends : res.ends → 0 < k := by
      intro he
      cases res with
      | jump j r q => cases he
      | done r v q => exact h2.1
      | call c rs v j args r q => exact h2.1
    refine ⟨k + 1, by omega, ?_, fun p hr hcu => ?_⟩
    · cases res with
      | jump j r q => obtain ⟨τ, w, a1, a2, a3, a4, a5⟩ := h2; exact ⟨τ, w, a1, a2, a3, a4, by rw [less_succ]; exact a5⟩
      | done r v q => exact ⟨Nat.succ_pos k, by rw [less_succ]; exact h2.2⟩
      | call c rs v j args r q => exact ⟨Nat.succ_pos k, by rw [less_succ]; exact h2.2⟩
    · have hpos := cu_steps hcu (Nat.succ_pos k)
      obtain ⟨p', s1, s2, s3⟩ := f4 p hpos hr
      have hcu' : p'.cu.toInt = p.cu.toInt - 1 := by rw [s2]; exact cu_pred hpos
      exact Does.cons (c := 1) s1 hcu' (step_data s1 (by rw [hr.pc]; exact hns)) hends (h3 p' s3 (by omega))
  induction h with
  | miss => intro ρ m res v ht; simp [gtree] at ht
  | @jump n σ j args τ hτ h =>
    intro ρ m res v ht hn hv hu
    simp only [gtree, Option.some.injEq] at ht
    subst ht
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hA _ τ hτ).2
    obtain ⟨g1, g2, v', g3, g4⟩ := entails_units (ρ := ρ) (hA _ τ hτ).1 h hw
    rw [hv] at g3; cases g3
    refine ⟨0, by omega, ⟨τ, w, hτ, g1, hw, g2, by rw [less_zero]; exact g4⟩, fun p hr _ => ⟨p, .refl p, by simp, ⟨rfl, rfl⟩, fun τ' hτ' => ?_⟩⟩
    rw [hτ] at hτ'; cases hτ'
    exact entails_sound (hA _ τ hτ).1 h hr
  | call h =>
    intro ρ m res v ht hn hv hu
    have hok := h
    unfold callOk at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨-, h5⟩, -⟩, -⟩ := h
      simp only [gtree, Option.some.injEq] at ht
      subst ht
      refine ⟨1, by omega, ⟨by omega, ?_⟩, fun p hr hcu => ⟨p, _, _, _, .refl p, cu_steps hcu (by omega), by simp, ⟨rfl, rfl⟩, hr, hok, rfl, rfl⟩⟩
      rw [hv] at h5
      simp only [Option.map_some, Option.some.injEq] at h5
      rw [h5, Vl.ev_plus, show 1 = 0 + 1 from rfl, less_succ, less_zero]
    · cases h
  | one hs _ ih =>
    intro ρ m res v ht hn hv hu
    rcases kstep_sound (sys := sys) (m := m) hg hs hn with g | g
    · rw [g.1] at ht; cases ht
    · exact one (kstep_notcall hs) ih g ht hv hu
  | two hs _ _ ih₁ ih₂ =>
    intro ρ m res v ht hn hv hu
    rcases kstep_sound (sys := sys) (m := m) hg hs hn with g | g
    · exact one (kstep_notcall hs) ih₁ g ht hv hu
    · exact one (kstep_notcall hs) ih₂ g ht hv hu
  | ops hs _ ih =>
    intro ρ m res v ht hn hv hu
    rcases ops_sound (sys := sys) (m := m) hg hs hn _ with g | g
    · rw [g.1] at ht; cases ht
    · exact one (kstep_notcall hs) ih g ht hv hu
  | halt hs =>
    intro ρ m res v ht hn hv hu
    obtain ⟨r, u, e1, e2, e3⟩ := kstep_sound (sys := sys) (m := m) hg hs hn
    rw [e1] at ht; cases ht
    refine ⟨1, by omega, ⟨by omega, by rw [show 1 = 0 + 1 from rfl, less_succ, less_zero]; exact e2 v hv⟩, fun p hr hcu => ?_⟩
    have hpos := cu_steps hcu (by omega)
    obtain ⟨q, s1, s2, s3, sd, s4, s5⟩ := e3 p hpos hr
    exact ⟨p, q, .refl p, s1, s2, by rw [s3, cu_pred hpos]; rfl, sd, s4, s5⟩
  | @bytes n σ ps last σ' os t hs _ ih =>
    intro ρ m res v ht hn hv hu
    rw [gtree_wrap, Option.bind_eq_some_iff] at ht
    obtain ⟨q, hq, ht⟩ := ht
    obtain ⟨g1, g2, g3, g4⟩ := direct_sound hC hs hn hq
    obtain ⟨u1, u2⟩ := g2 v hu
    obtain ⟨k, h1, h2, h3⟩ := ih ht g1 (by rw [g3, hv]; rfl) (Vl.ok_plus (0 - 11) u1)
    rw [Vl.ev_plus, u2] at h2
    have hends : res.ends → 0 < k := by
      intro he
      cases res with
      | jump j r q => cases he
      | done r v q => exact h2.1
      | call c rs v j args r q => exact h2.1
    refine ⟨k + charge, by omega, ?_, fun p hr hcu => ?_⟩
    · cases res with
      | jump j r q => obtain ⟨τ, w, a1, a2, a3, a4, a5⟩ := h2; exact ⟨τ, w, a1, a2, a3, a4, by rw [less_charge]; exact a5⟩
      | done r v q => exact ⟨by have := h2.1; omega, by rw [less_charge]; exact h2.2⟩
      | call c rs v j args r q => exact ⟨by have := h2.1; omega, by rw [less_charge]; exact h2.2⟩
    · have hch : charge = 11 := rfl
      obtain ⟨p', s1, s2, s3, s4, s5⟩ := g4 p hr (by omega)
      exact Does.cons (c := charge) s1 (by omega) ⟨s3, s4⟩ hends (h3 p' s5 (by omega))
  | @peek n σ w a t ha hf _ ih =>
    intro ρ m res v ht hn hv hu
    simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨_, ⟨x, hx, rfl⟩, ht⟩ := ht
    have ha : a.ok ρ.size = true := by rw [hn]; exact ha
    obtain ⟨u1, u2⟩ := Grows.push ρ x v hu
    obtain ⟨k, h1, h2, h3⟩ := ih ht (by rw [KSt.peek, (bound_same _ _ _ _).1]; simp [hn]) (by rw [KSt.peek, (bound_same _ _ _ _).2]; exact hv) u1
    refine ⟨k, by omega, by rw [← u2]; exact h2, fun p hr hcu => h3 p ?_ hcu⟩
    have K := hr.push x
    have ev : (Vl.v σ.n 0).ev (ρ.push x) = x := by rw [← hn]; exact Vl.ev_new ρ x
    refine KRel.bound (σ := { σ with n := σ.n + 1, cells := ⟨a, w, .v σ.n 0⟩ :: σ.cells }) { K with cells := fun c hc => ?_ } (by simp [Vl.ok, hn]) (UInt64.zero_le) (by rw [ev]; exact load_le hx)
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨(Grows.push ρ x a ha).1, by simp [Vl.ok, hn], ?_⟩
      show p.mem.load w (a.ev (ρ.push x)) = some ((Vl.v σ.n 0).ev (ρ.push x))
      rw [Vl.ev_push ha, hr.mem.load w _ (fresh_sound hr.bnds hf), hx, ← hn, Vl.ev_new]
    · exact (hr.cells c hc).push x
  | @pay n σ w a x t ho _ ih =>
    intro ρ m res v ht hn hv hu
    simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨_, ⟨m', hm, rfl⟩, ht⟩ := ht
    obtain ⟨e1, e2⟩ := pay_same σ w a
    obtain ⟨k, h1, h2, h3⟩ := ih ht (by rw [e1]; exact hn) (by rw [e2]; exact hv) hu
    exact ⟨k, by omega, h2, fun p hr hcu => h3 p (hr.pay ho hm) hcu⟩
  | @ask n σ w32 c a b yes no ha hb _ _ ih₁ ih₂ =>
    intro ρ m res v ht hn hv hu
    have half : ∀ (s : Bool) (t' : GTree), jccV w32 c (a.ev ρ) (b.ev ρ) = s → gtree P.version t' ρ m = some res → (∀ {ρ : Vals} {m : GuestMem} {res : Res} {v : Vl}, gtree P.version t' ρ m = some res →
          ρ.size = (σ.side w32 c a b s).n → (σ.side w32 c a b s).units = some v → v.ok ρ.size = true → ∃ k, k ≤ n ∧ Units A (v.ev ρ) k res ∧
            ∀ p, KRel L (σ.side w32 c a b s) ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res) →
        ∃ k, k ≤ n + 1 ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res := by
      intro s t' hj ht' ih
      obtain ⟨v', u1, u2, u3⟩ := side_units hj hv hu
      obtain ⟨k, h1, h2, h3⟩ := ih ht' (hn.trans (side_n ..).symm) u1 u2
      exact ⟨k, by omega, by rw [← u3]; exact h2, fun p hr hcu => h3 p (hr.side (by rw [hn]; exact ha) (by rw [hn]; exact hb) hj) hcu⟩
    simp only [gtree] at ht
    split at ht
    · rename_i hj; exact half true yes hj ht ih₁
    · rename_i hj; exact half false no (by simpa using hj) ht ih₂

/-! ## The graph -/

set_option maxRecDepth 4000 in
/-- **From call to call**: the program follows the graph from node to node, to a call or its end. -/
theorem gseg_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C) {G : Graph} {A : Array KSt} {F : Nat} (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true)
    (hc : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → Tracks P L C A F τ (G.nodes.getD j .miss)) {res : Res} :
    ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (τ : KSt) (v : Vl), gseg P.version G n j ρ m = some res → A[j]? = some τ → ρ.size = τ.n → τ.units = some v → v.ok ρ.size = true →
      res.ends ∧ ∃ k, k ≤ n * F ∧ Units A (v.ev ρ) k res ∧ ∀ p, KRel L τ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L C A p k res
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [gseg] at h
  | n + 1, j, ρ, m, τ, v, h, hτ, hn, hv, hu => by
    unfold gseg at h
    split at h
    · rename_i j' ρ' m₁ ht
      obtain ⟨k, h1, ⟨τ', v', g1, g2, gv, g3, g4⟩, h3⟩ := tracks_sound hg hC hA (hc _ τ hτ) ht hn hv hu
      obtain ⟨he, l, i2, i3, i4⟩ := gseg_sound hg hC hA hc n j' ρ' m₁ τ' v' h g1 g2 gv g3
      refine ⟨he, k + l, by rw [Nat.succ_mul]; omega, ?_, fun p hr hcu => ?_⟩
      · cases res with
        | jump => cases he
        | done r v q => exact ⟨by have := i3.1; omega, by rw [i3.2, g4, less_less]⟩
        | call c rs v j args r q => exact ⟨by have := i3.1; omega, by rw [i3.2, g4, less_less]⟩
      obtain ⟨q, s1, s2, s3, s4⟩ := h3 p hr (by omega)
      have := i4 q (s4 τ' g1) (by omega)
      have tr : ∀ {z}, SameData q z → SameData p z := fun h => ⟨h.1.trans s3.1, h.2.trans s3.2⟩
      cases res with
      | jump => cases he
      | done r v m' =>
        have hl := i3.1
        obtain ⟨q', z, t1, t2, t3, t4, t5, t6⟩ := this
        exact ⟨q', z, s1.trans t1, t2, t3, by omega, tr t5, t6⟩
      | call c rs v j args r m' =>
        have hl := i3.1
        obtain ⟨q', σ, regs, u, t1, t2, t3, t4, t5⟩ := this
        exact ⟨q', σ, regs, u, s1.trans t1, t2, by omega, tr t4, t5⟩
    · rename_i hnj
      have he : res.ends := by
        cases res with
        | jump j' ρ' m' => exact absurd h (hnj j' ρ' m')
        | done => trivial
        | call => trivial
      obtain ⟨k, h1, h2, h3⟩ := tracks_sound hg hC hA (hc _ τ hτ) h hn hv hu
      exact ⟨he, k, by rw [Nat.succ_mul]; omega, h2, h3⟩

theorem toUInt64_nonneg {c : Int64} (h : 0 ≤ c.toInt) : (c.toUInt64.toNat : Int) = c.toInt := by
  have h1 : c.toUInt64.toNat = c.toBitVec.toNat := rfl
  have h2 : c.toInt = c.toBitVec.toInt := rfl
  have h3 := c.toBitVec.isLt
  have h4 := BitVec.toInt_eq_toNat_cond c.toBitVec
  rw [h1, h2]
  rw [h2] at h
  split at h4 <;> omega

theorem toInt64_nonneg {u : UInt64} (h : u.toNat < 2 ^ 63) : 0 ≤ u.toInt64.toInt := by
  have h2 : u.toInt64.toInt = u.toBitVec.toInt := rfl
  have h1 : u.toBitVec.toNat = u.toNat := rfl
  have h4 := BitVec.toInt_eq_toNat_cond u.toBitVec
  rw [h2]
  split at h4 <;> omega

/-- Units that did not go below zero were there. -/
theorem paid {c : Int64} {k : Nat} {u : UInt64} (hc : 0 ≤ c.toInt) (hk : k < 2 ^ 62) (hu : u = less c.toUInt64 k) (h : u.toNat < 2 ^ 63) : (k : Int) ≤ c.toInt ∧ (u.toNat : Int) = c.toInt - k := by
  have hx := less_toNat c.toUInt64 k (by omega)
  rw [← hu] at hx
  have hv := toUInt64_nonneg hc
  have := Int64.toInt_lt c
  omega

/-- **A graph**: the program follows it from call to call, to its end. -/
theorem grun_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C) {G : Graph} {A : Array KSt} {F f : Nat} (hf : f * F < 2 ^ 62)
    (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true) (hc : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → Tracks P L C A F τ (G.nodes.getD j .miss)) {out : Outcome} (ho : out.units.toNat < 2 ^ 63) :
    ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (p : VmState) (τ : KSt), grun P.version sys G f n j ρ m p.returnData p.returnProgramId = some out → A[j]? = some τ → KRel L τ ρ m p → 0 ≤ p.cu.toInt →
      ∃ q z, Reach P sys p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧ z.returnProgramId = out.returnProgramId ∧
        World L z.mem ∧ MemRel (OwnAddr L) z.mem out.mem
  | 0, _, _, _, _, _, h, _, _, _ => by simp [grun] at h
  | n + 1, j, ρ, m, p, τ, h, hτ, hr, hcu => by
    unfold grun at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hA j τ hτ).2
    split at h
    · rename_i r u m' hs
      cases h
      obtain ⟨-, k, k1, ⟨k2, k3⟩, k4⟩ := gseg_sound hg hC hA hc f j ρ m τ v hs hτ hr.vars hv (hr.units v hv).1
      rw [← (hr.units v hv).2] at k3
      obtain ⟨p1, p2⟩ := paid hcu (by omega) k3 ho
      obtain ⟨q, z, s1, s2, s3, s4, s5, s6, s7⟩ := k4 p hr p1
      have hz : 0 ≤ z.cu.toInt := by omega
      have := toUInt64_nonneg hz
      exact ⟨q, z, s1, s2, s3, UInt64.toNat_inj.mp (by dsimp only at p2 ⊢; omega), s5.1, s5.2, s6, s7⟩
    · rename_i c rs u j' args ρ' m' hs
      split at h
      · rename_i hu
        split at h
        · rename_i z hz
          obtain ⟨-, k, k1, ⟨k2, k3⟩, k4⟩ := gseg_sound hg hC hA hc f j ρ m τ v hs hτ hr.vars hv (hr.units v hv).1
          rw [← (hr.units v hv).2] at k3
          obtain ⟨p1, p2⟩ := paid hcu (by omega) k3 hu
          obtain ⟨q, σ, regs, w, s1, s2, s3, s4, s5, s6, rfl, rfl⟩ := k4 p hr p1
          rw [← s4.1, ← s4.2] at hz
          obtain ⟨p', τ', t1, t2, t3, t4, t5, t6⟩ := call_step hC (fun j τ h => (hA j τ h).1) s5 s2 s6 hz
          rw [← t4, ← t5] at h
          have hnn : 0 ≤ p'.cu.toInt := by rw [t3]; exact hC.units c _ z (toInt64_nonneg hu) hz
          obtain ⟨q', z', u1, u2, u3⟩ := grun_sound hg hC hf hA hc ho n j' _ _ p' τ' h t2 t6 hnn
          exact ⟨q', z', s1.trans (.cons t1 u1), u2, u3⟩
        · cases h
      · cases h
    · cases h

/-! ## The program -/

/-- How the runtime starts a program. -/
structure Starts (P : VerifiedProgram) (L : Lims) (p : VmState) : Prop where
  /-- The graph begins where the program does. -/
  whole : L.entry = none := by rfl
  pc : p.pc = P.entryPc
  size : p.regs.size = 11
  regs : p.regs[0]! = 0 ∧ p.regs[1]! = 0x400000000 ∧ (∀ r, 3 ≤ r → r < 10 → p.regs[r]! = 0) ∧ p.regs[10]! = 0x200001000
  frames : p.frames = #[]
  world : World L p.mem
  /-- The stack and the heap are zero. -/
  zero : ∀ a, OwnAddr L a → ZeroAt p.mem a
  /-- The facts hold. -/
  facts : ∀ a, L.given a 1 = true → FirstAt L p.mem a

/-- **What a host compares.** If every fact has its bytes in memory, the facts hold as `Starts` wants it. No fact is on the stack or the heap. -/
theorem facts_held {m : GuestMem} (ho : ∀ f ∈ L.facts, ∀ i, i < f.2.size → L.own (f.1 + i) 1 = false)
    (h : ∀ f ∈ L.facts, ∀ i, i < f.2.size → ∀ ix j, j < (regionAt m ix).data.size → (regionAt m ix).vaddr.toNat + j = f.1 + i → (regionAt m ix).data.get! j = f.2.get! i) :
    ∀ a, L.given a 1 = true → FirstAt L m a := by
  intro a hg ix j hj he
  unfold Lims.given at hg
  obtain ⟨g, hg1, hg2⟩ := List.any_eq_true.mp hg
  rw [decide_eq_true_eq] at hg2
  unfold Lims.byte
  cases hf : L.facts.find? fun f => decide (f.1 ≤ a ∧ a < f.1 + f.2.size) with
  | none =>
    have := List.find?_eq_none.mp hf g hg1
    simp only [decide_eq_true_eq] at this
    omega
  | some f =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    rw [decide_eq_true_eq] at hp
    have e : f.1 + (a - f.1) = a := by omega
    have hown := ho f hm (a - f.1) (by omega)
    rw [e] at hown
    rw [ite_eq_right (by rw [hown]; decide)]
    exact h f hm (a - f.1) (by omega) ix j hj (by rw [e]; exact he)

/-- What the graph knows of the program's own start. -/
theorem start_whole (h : L.entry = none) : startSt P L =
    { pc := P.entryPc, regs := startRegs, frames := [], units := some (.v 1 0), cells := [], stale := [], bnds := [], n := 2,
      zero := (0x200000000, 0x200000000 + L.stack) :: (0x300000000, 0x300000000 + L.heap) :: L.facts.map fun f => (f.1, f.1 + f.2.size) } := by
  unfold startSt; rw [h]

theorem starts_rel {p : VmState} (h : Starts P L p) : KRel L (startSt P L) #[p.regs[2]!, p.cu.toUInt64] p.mem p where
  pc := by rw [start_whole h.whole]; exact h.pc
  vars := by rw [start_whole h.whole]; rfl
  psz := h.size
  ssz := by rw [start_whole h.whole]; rfl
  regs := by
    obtain ⟨h0, h1, hr, h10⟩ := h.regs
    rw [start_whole h.whole]
    intro r hr'
    have key : ∀ (c y : UInt64), y = c → Is #[p.regs[2]!, p.cu.toUInt64] (some (.k c)) y := by
      intro c y e; rw [e]; exact .const _ c
    match r, hr' with
    | 0, _ => exact key _ _ h0
    | 1, _ => exact key _ _ h1
    | 2, _ => intro v hv; cases hv; exact ⟨rfl, by simp [Vl.ev]⟩
    | 3, _ => exact key _ _ (hr 3 (by omega) (by omega))
    | 4, _ => exact key _ _ (hr 4 (by omega) (by omega))
    | 5, _ => exact key _ _ (hr 5 (by omega) (by omega))
    | 6, _ => exact key _ _ (hr 6 (by omega) (by omega))
    | 7, _ => exact key _ _ (hr 7 (by omega) (by omega))
    | 8, _ => exact key _ _ (hr 8 (by omega) (by omega))
    | 9, _ => exact key _ _ (hr 9 (by omega) (by omega))
    | 10, _ => exact key _ _ h10
    | n + 11, h => omega
  frames := by rw [h.frames, start_whole h.whole]; exact .nil
  units := fun v hv => by rw [start_whole h.whole] at hv; cases hv; exact ⟨rfl, by simp [Vl.ev]⟩
  cells := fun c hc => by rw [start_whole h.whole] at hc; cases hc
  mem := .refl _ _
  bnds := fun b hb => by rw [start_whole h.whole] at hb; cases hb
  world := h.world
  own := fun a ⟨s, hs, _⟩ => by rw [start_whole h.whole] at hs; cases hs
  zero := fun a ⟨s, hs, h1, h2⟩ => by
    rw [start_whole h.whole] at hs
    simp only [List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | rfl | ⟨f, hf, rfl⟩
    · exact .of_zero (.inl ⟨h1, h2⟩) (h.zero a (.inl ⟨h1, h2⟩))
    · exact .of_zero (.inr ⟨h1, h2⟩) (h.zero a (.inr ⟨h1, h2⟩))
    · refine h.facts a ?_
      unfold Lims.given
      rw [List.any_eq_true]
      exact ⟨f, hf, by rw [decide_eq_true_eq]; dsimp only at h1 h2; omega⟩

/-! ### In the middle of a run -/

/-- **The host's test** in the middle of a run. No caller is waiting, and what the graph counts on is so. -/
def Midway.holds (E : Midway) (q : VmState) : Bool :=
  decide (q.pc = E.pc) && q.frames.isEmpty && (List.range 11).all (fun r => match E.pins.getD r none with | some c => decide (q.regs[r]! = c) | none => true) &&
    E.words.all fun w => decide (q.mem.load w.2.1 w.1 = some w.2.2)

/-- The graph's variables there: the registers and the units. -/
def Midway.vals (q : VmState) : Vals := q.regs.push q.cu.toUInt64

theorem Midway.state_eq (E : Midway) : ∃ l, E.state = { E.bare with cells := l } ∧ ∀ c ∈ l, ∃ w ∈ E.words, c = ⟨.k w.1, w.2.1, .k w.2.2⟩ := by
  unfold Midway.state
  dsimp only
  split
  · exact ⟨_, rfl, fun c hc => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc; exact ⟨w, hw, rfl⟩⟩
  · exact ⟨[], rfl, fun c hc => (nomatch hc)⟩

/-- **Where the test holds, the program's state is what the graph takes it for.** -/
theorem Midway.rel {E : Midway} {q : VmState} (h : E.holds q = true) (hz : q.regs.size = 11) (hW : World L q.mem) : KRel L E.state (Midway.vals q) q.mem q := by
  unfold Midway.holds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hn : (Midway.vals q).size = 12 := by simp [Midway.vals, hz]
  obtain ⟨l, e, hl⟩ := E.state_eq
  rw [e]
  have key : ∀ r, r < 11 → Is (Midway.vals q) (E.reg r) q.regs[r]! := by
    intro r hr v hv
    have h3 := h3 r hr
    unfold Midway.reg at hv
    split at hv
    · cases hv
    split at hv
    · rename_i c hc
      rw [hc] at h3
      cases hv
      exact ⟨rfl, by simpa [Vl.ev] using h3⟩
    · cases hv
      refine ⟨by simp only [Vl.ok, hn, decide_eq_true_eq]; omega, ?_⟩
      simp only [Vl.ev, Midway.vals, Array.getD_eq_getD_getElem?, Array.getElem?_push]
      rw [ite_eq_right (by omega), Array.getElem?_eq_getElem (by omega), getElem!_pos q.regs r (by omega)]
      simp
  exact
    { pc := h1
      vars := hn
      psz := hz
      ssz := rfl
      regs := fun r hr => by
        match r, hr with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => exact key _ (by omega)
        | n + 11, h => omega
      frames := by rw [h2]; exact .nil
      units := fun v hv => by
        cases hv
        refine ⟨by simp only [Vl.ok, hn]; decide, ?_⟩
        simp only [Vl.ev, Midway.vals, Array.getD_eq_getD_getElem?, Array.getElem?_push, hz, ↓reduceIte, Option.getD_some, UInt64.add_zero]
      cells := fun c hc => by
        obtain ⟨w, hw, rfl⟩ := hl c hc
        exact ⟨rfl, rfl, h4 w hw⟩
      mem := .refl _ _
      bnds := fun b hb => (nomatch hb)
      world := hW
      own := fun a ⟨s, hs, _⟩ => (nomatch hs)
      zero := fun a ⟨s, hs, _⟩ => (nomatch hs) }

/-- Where a graph begins: at the program's start, or in the middle of a run where the test holds. -/
def BeginsAt (P : VerifiedProgram) (L : Lims) (p : VmState) : Prop := match L.entry with
  | none => Starts P L p
  | some E => E.holds p = true ∧ p.regs.size = 11 ∧ World L p.mem ∧ ∀ a, L.given a 1 = true → FirstAt L p.mem a

/-- The values of the first node's parameters. -/
def startVals (L : Lims) (p : VmState) : Vals := match L.entry with | some _ => Midway.vals p | none => #[p.regs[2]!, p.cu.toUInt64]

theorem Starts.begins {p : VmState} (h : Starts P L p) : BeginsAt P L p := by unfold BeginsAt; rw [h.whole]; exact h
theorem Starts.vals {p : VmState} (h : Starts P L p) : startVals L p = #[p.regs[2]!, p.cu.toUInt64] := by unfold startVals; rw [h.whole]

theorem BeginsAt.world {p : VmState} (h : BeginsAt P L p) : World L p.mem := by
  unfold BeginsAt at h; split at h
  · exact Starts.world h
  · exact h.2.2.1
theorem BeginsAt.size {p : VmState} (h : BeginsAt P L p) : p.regs.size = 11 := by
  unfold BeginsAt at h; split at h
  · exact Starts.size h
  · exact h.2.1

theorem begins_rel {p : VmState} (h : BeginsAt P L p) : KRel L (startSt P L) (startVals L p) p.mem p := by
  cases he : L.entry with
  | none =>
    have hs : Starts P L p := by unfold BeginsAt at h; rw [he] at h; exact h
    rw [hs.vals]; exact starts_rel hs
  | some E =>
    unfold BeginsAt at h
    unfold startSt startVals
    rw [he] at h ⊢
    refine { Midway.rel h.1 h.2.1 h.2.2.1 with zero := ?_ }
    rintro a ⟨s, hs, h1, h2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    refine h.2.2.2 a ?_
    unfold Lims.given
    rw [List.any_eq_true]
    exact ⟨f, hf, by rw [decide_eq_true_eq]; dsimp only at h1 h2; omega⟩

/-- What the graph knows of the units and the registers there. -/
theorem start_mid {E : Midway} (he : L.entry = some E) : (startSt P L).units = some (.v 11 0) ∧ ∀ r, r < 11 → (startSt P L).regs.getD r none = E.reg r := by
  obtain ⟨l, e, -⟩ := E.state_eq
  unfold startSt
  rw [he]
  dsimp only
  rw [e]
  refine ⟨rfl, fun r hr => ?_⟩
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  | n + 11, h => omega

theorem startVals_size {p : VmState} (h : BeginsAt P L p) : (startVals L p).size = startSize L := by
  have := h.size
  unfold startVals startSize
  cases L.entry <;> simp [Midway.vals, this]

/-- The first node's arguments are worth its parameters. -/
theorem startArgs_ev {p : VmState} (h : BeginsAt P L p) : (startArgs L).map (·.ev (startVals L p)) = startVals L p := by
  have hz := h.size
  unfold startArgs startVals
  cases L.entry with
  | none => simp [Vl.ev]
  | some E =>
    have hn : (Midway.vals p).size = 12 := by simp [Midway.vals, hz]
    apply Array.ext
    · simp [Midway.args, hn]
    · intro i h1 h2
      rw [hn] at h2
      match i, h2 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => simp [Midway.args, Vl.ev, Array.getD_eq_getD_getElem?, hn]
      | n + 12, h => omega

theorem Midway.reg_ok (E : Midway) {r : Nat} (hr : r < 12) : optOk 12 (E.reg r) = true := by
  unfold Midway.reg
  split
  · rfl
  split
  · rfl
  · exact decide_eq_true hr

theorem Midway.reg_ent (E : Midway) {r : Nat} (hr : r < 12) : entReg Midway.args (E.reg r) (E.reg r) = true := by
  unfold Midway.reg
  split
  · rfl
  split
  · simp [entReg, Vl.sub]
  · have : Midway.args.getD r (.k 0) = .v r 0 := by
      match r, hr with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
      | n + 12, h => omega
    simp [entReg, Vl.sub, this, Vl.plus]

/-- The accounts as the program leaves them: every region but the stack and the heap has the same bytes. -/
def SameAccounts (p g : GuestMem) : Prop :=
  SameLay p g ∧ ∀ ix, ix ≠ .flat .stack → ix ≠ .flat .heap → ∀ i, i < (regionAt p ix).data.size → (regionAt p ix).data.get! i = (regionAt g ix).data.get! i

/-- An address as a number. -/
abbrev m0 (a : UInt64) : Nat := a.toNat

theorem accounts_same {p g : GuestMem} (hW : World L p) (h : MemRel (OwnAddr L) p g) : SameAccounts p g := by
  refine ⟨h.lay, fun ix h1 h2 i hi => h.byte ix i hi fun ho => ?_⟩
  have hs : m0 p.stack.vaddr = 0x200000000 := by rw [hW.stack.1]; rfl
  have hh : m0 p.heap.vaddr = 0x300000000 := by rw [hW.heap.1]; rfl
  have b1 := hW.stack.2.1; have b2 := hW.heap.2.1
  rcases ho with ⟨a, b⟩ | ⟨a, b⟩
  · refine hW.apart ix (.flat .stack) i ((regionAt p ix).vaddr.toNat + i - 0x200000000) h1 hi (by simp only [regionAt, getRegion] at *; omega) ?_
    show _ = m0 p.stack.vaddr + _
    omega
  · refine hW.apart ix (.flat .heap) i ((regionAt p ix).vaddr.toNat + i - 0x300000000) h2 hi (by simp only [regionAt, getRegion] at *; omega) ?_
    show _ = m0 p.heap.vaddr + _
    omega

/-- **A graph that follows the program**: `A` says what is known at its nodes, `F` how many instructions a node has at most. The check is one way to
see it (`certify_follows`), and a graph that was made by following the program has it (`KindWeave.lean`). -/
structure Follows (P : VerifiedProgram) (L : Lims) (S : CallSpec) (G : Graph) (A : Array KSt) (F : Nat) : Prop where
  gaps : P.cfg.enableStackFrameGaps = false
  wf : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true
  start : ∃ σ, A[0]? = some σ ∧ entails (startSt P L) σ (startArgs L) = true
  nodes : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → Tracks P L S A F τ (G.nodes.getD j .miss)

/-- **What such a graph is worth.** The program starts as the runtime starts it (`Starts`), with some units, and the host keeps its promise about
system calls (`Obeys`). If the graph gives an answer, with units that are not negative, the program ends well with the same value, units and return data, and
the same accounts. -/
theorem Follows.sound {S : CallSpec} (hS : Obeys sys S) {G : Graph} {A : Array KSt} {F : Nat} (hC : Follows P L S G A F) {p : VmState} (hp : BeginsAt P L p) {f n : Nat} (hf : f * F < 2 ^ 62)
    (hcu : 0 ≤ p.cu.toInt) {out : Outcome} (h : grun P.version sys G f n 0 (startVals L p) p.mem p.returnData p.returnProgramId = some out)
    (ho : out.units.toNat < 2 ^ 63) :
    ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧
      z.returnProgramId = out.returnProgramId ∧ SameAccounts z.mem out.mem := by
  obtain ⟨σ, hσ, h0⟩ := hC.start
  have e := entails_sound (hC.wf 0 σ hσ).1 h0 (begins_rel hp)
  rw [startArgs_ev hp] at e
  obtain ⟨q, z, ⟨k, s1⟩, s2, s3, s4, s5, s6, s7, s8⟩ := grun_sound hC.gaps hS hf hC.wf hC.nodes ho n 0 _ _ p σ h hσ e hcu
  refine ⟨k + 1, z, fun e => ?_, s3, s4, s5, s6, accounts_same s7 s8⟩
  rw [Nat.add_assoc, s1.run, Nat.add_comm 1 e, runFuel, s2]

/-- An accepted graph follows the program. -/
theorem certify_follows {S : CallSpec} {C : KCert} (hC : certifyKind P L S C = true) : Follows P L S C.graph C.states C.fuel := by
  unfold certifyKind at hC
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨⟨⟨hg, hw⟩, h0⟩, hc⟩ := hC
  refine ⟨hg, fun j τ hj => ?_, ?_, fun j τ hj => ?_⟩
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hj
    simpa using (Array.all_eq_true.mp hw) j hlt
  · split at h0
    · rename_i σ hσ; exact ⟨σ, hσ, h0⟩
    · cases h0
  · rw [List.all_eq_true] at hc
    have := hc j (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hj).1)
    rw [hj] at this; exact chk_tracks _ _ _ this

/-- **What an accepted graph is worth.** -/
theorem certifyKind_sound {S : CallSpec} (hS : Obeys sys S) {C : KCert} (hC : certifyKind P L S C = true) {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * C.fuel < 2 ^ 62)
    (hcu : 0 ≤ p.cu.toInt) {out : Outcome} (h : grun P.version sys C.graph f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId = some out)
    (ho : out.units.toNat < 2 ^ 63) :
    ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧
      z.returnProgramId = out.returnProgramId ∧ SameAccounts z.mem out.mem :=
  (certify_follows hC).sound hS hp.begins hf hcu (by rw [hp.vals]; exact h) ho

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.certifyKind_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.Follows.sound
