-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCodeStep

/-!
# Following the code of a graph

`qstep_sound`, `qlog_sound`: one instruction (or the three that fill a pair). `Walk`: how a run that has stopped went through a tree of the graph.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {Q : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {Y : Lay} {m₀ : GuestMem}

/-! ## One instruction -/

/-- The machine stops with an error, on the memory it had. -/
def Stops (Q : VerifiedProgram) (sys : SyscallHandler) (q : VmState) : Prop := ∃ c z, stepInsn Q sys q = .halt c z ∧ c ≠ .ok ∧ z.mem = q.mem

/-- The code goes to where it gives up. -/
def Loses (Q : VerifiedProgram) (sys : SyscallHandler) (q : VmState) : Prop := ∃ q', stepInsn Q sys q = .cont q' ∧ q'.mem = q.mem ∧ missAt Q q'.pc = true ∧ q'.frames = #[] ∧ q'.regs.size = 11

def Goes (Q : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (Y : Lay) (m₀ : GuestMem) (t : GTree) (ρ : Vals) (m : GuestMem) (q : VmState) (s' : QSt) (t' : GTree) : Prop :=
  ∃ q' ρ' m', stepInsn Q sys q = .cont q' ∧ SameData q q' ∧ gtree Q.version t ρ m = gtree Q.version t' ρ' m' ∧ ρ'.size = s'.st.n ∧ QRel L Y m₀ s' ρ' m' q'

def Adv (Q : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (Y : Lay) (m₀ : GuestMem) (t : GTree) (ρ : Vals) (m : GuestMem) (q : VmState) : QNext → Prop
  | .one s' t' => Stops Q sys q ∨ Loses Q sys q ∨ Goes Q sys L Y m₀ t ρ m q s' t'
  | .two s₁ t₁ s₂ t₂ => Goes Q sys L Y m₀ t ρ m q s₁ t₁ ∨ Goes Q sys L Y m₀ t ρ m q s₂ t₂

theorem no_frames {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) (h : σ.frames.isEmpty = true) : p.frames = #[] := by
  have := hr.frames.length
  rw [List.isEmpty_iff.mp h] at this
  simp only [List.length_nil, List.length_reverse, Array.length_toList] at this
  exact Array.eq_empty_of_size_eq_zero this.symm

theorem storeOf_none {i : Insn} {σ : KSt} (h : storeOf σ i = none) (τ : KSt) : storeOf τ i = none := by cases i <;> simp_all [storeOf]

theorem neg_jcc {c d : JmpCond} (h : negate c = some d) (x y : UInt64) : evalJcc64 d x y = !evalJcc64 c x y := by
  have u : ∀ x y : UInt64, decide (x ≤ y) = !decide (x > y) := fun x y => by
    rw [Bool.eq_iff_iff]; simp [UInt64.not_lt]
  have s : ∀ x y : Int64, decide (x ≤ y) = !decide (x > y) := fun x y => by
    rw [Bool.eq_iff_iff]; simp [Int64.not_lt]
  cases c <;> cases h <;> simp only [evalJcc64, bne, Bool.not_not, u, s, ge_iff_le, gt_iff_lt]

theorem swap_jcc (c : JmpCond) (x y : UInt64) : evalJcc64 (swapped c) y x = evalJcc64 c x y := by
  cases c <;> simp only [evalJcc64, swapped, ge_iff_le, gt_iff_lt, UInt64.and_comm, bne, BEq.comm]

theorem asks_sound {c c' : JmpCond} {a b a' b' : Vl} {r : Bool} (h : asks c a b c' a' b' = some r) (ρ : Vals) :
    evalJcc64 c' (a'.ev ρ) (b'.ev ρ) = (evalJcc64 c (a.ev ρ) (b.ev ρ) == r) := by
  unfold asks at h
  split at h
  · rename_i hc
    cases h
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp
    · rw [swap_jcc]; simp
  · split at h
    · rename_i d hd
      split at h
      · rename_i hc
        cases h
        rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [neg_jcc hd]; simp
        · rw [swap_jcc, neg_jcc hd]; simp
      · cases h
    · cases h

theorem neg_jcc32 {c d : JmpCond} (h : negate c = some d) (x y : UInt64) : evalJcc32 d x y = !evalJcc32 c x y := by
  have u : ∀ x y : UInt32, decide (x ≤ y) = !decide (x > y) := fun x y => by
    rw [Bool.eq_iff_iff]; simp [UInt32.not_lt]
  have s : ∀ x y : Int32, decide (x ≤ y) = !decide (x > y) := fun x y => by
    rw [Bool.eq_iff_iff]; simp [Int32.not_lt]
  cases c <;> cases h <;> simp only [evalJcc32, bne, Bool.not_not, u, s, ge_iff_le, gt_iff_lt]

theorem swap_jcc32 (c : JmpCond) (x y : UInt64) : evalJcc32 (swapped c) y x = evalJcc32 c x y := by
  cases c <;> simp only [evalJcc32, swapped, ge_iff_le, gt_iff_lt, UInt32.and_comm, bne, BEq.comm]

theorem asksIn_sound {w w' : Bool} {c c' : JmpCond} {a b a' b' : Vl} {r : Bool} (h : asksIn w c a b w' c' a' b' = some r) (ρ : Vals) :
    jccV w' c' (a'.ev ρ) (b'.ev ρ) = (jccV w c (a.ev ρ) (b.ev ρ) == r) := by
  unfold asksIn at h
  split at h
  rotate_left
  · cases h
  rename_i hw; subst hw
  cases w with
  | false => exact asks_sound h ρ
  | true =>
    show evalJcc32 _ _ _ = (evalJcc32 _ _ _ == r)
    unfold asks at h
    split at h
    · rename_i hc
      cases h
      rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp
      · rw [swap_jcc32]; simp
    · split at h
      · rename_i d hd
        split at h
        · rename_i hc
          cases h
          rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rw [neg_jcc32 hd]; simp
          · rw [swap_jcc32, neg_jcc32 hd]; simp
        · cases h
      · cases h

theorem step_jump {i : Insn} {q : VmState} {σ : KSt} {ρ : Vals} {m : GuestMem} (hr : KRel L σ ρ m q) (hc : 0 < q.cu) (hlt : ¬ σ.pc ≥ Q.numSlots) (hi : Q.insns[σ.pc]! = some i) {w : Bool} {c : JmpCond}
    {a b : Vl} {taken : Nat} (h : jumpOf σ i = some (w, c, some a, some b, taken)) :
    (a.ok ρ.size = true ∧ b.ok ρ.size = true) ∧ stepInsn Q sys q = .cont { q with cu := q.cu - 1, pc := if jccV w c (a.ev ρ) (b.ev ρ) then taken else σ.pc + 1 } := by
  cases i <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl, ha, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := hr.reg' _ _ ha
    first
    | (cases hb
       refine ⟨⟨a1, rfl⟩, ?_⟩
       unfold stepInsn
       rw [ite_eq_right (not_le_zero hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
       dsimp only [VmState.getReg] at a2 ⊢
       rw [a2]; rfl)
    | (obtain ⟨b1, b2⟩ := hr.reg' _ _ hb
       refine ⟨⟨a1, b1⟩, ?_⟩
       unfold stepInsn
       rw [ite_eq_right (not_le_zero hc), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
       dsimp only [VmState.getReg] at a2 b2 ⊢
       rw [a2, b2]; rfl)

theorem qjump_sound {s : QSt} {t : GTree} {nx : QNext} {ρ : Vals} {m : GuestMem} {q : VmState} (h : qjump Q s t = some nx) (hn : ρ.size = s.st.n) (hr : QRel L Y m₀ s ρ m q) (hc : 0 < q.cu)
    (hlt : ¬ s.st.pc ≥ Q.numSlots) : Adv Q sys L Y m₀ t ρ m q nx := by
  unfold qjump at h
  rw [ite_eq_right hlt] at h
  split at h
  · rename_i w c a b taken hj
    rw [Option.bind_eq_some_iff] at hj
    obtain ⟨i, hi, hj⟩ := hj
    obtain ⟨ha, hstep⟩ := step_jump (sys := sys) hr.rel hc hlt hi hj
    have go : ∀ (yes : Bool) (pc : Nat) (t' : GTree), jccV w c (a.ev ρ) (b.ev ρ) = yes → (if yes then taken else s.st.pc + 1) = pc → gtree Q.version t ρ m = gtree Q.version t' ρ m →
        Goes Q sys L Y m₀ t ρ m q { s with st := (s.st.side w c a b yes).next pc } t' := by
      intro yes pc t' he hpc ht
      refine ⟨_, ρ, m, hstep, ⟨rfl, rfl⟩, ht, hn.trans (side_n s.st w c a b yes).symm, ?_⟩
      have := (hr.rel.side (w32 := w) ha.1 ha.2 he).next pc
      rw [he, hpc]
      exact hr.keep (.refl ρ) this rfl hr.blank
    have single : qjump.one Q s t taken (s.st.pc + 1) ((s.st.side w c a b true).next taken) ((s.st.side w c a b false).next (s.st.pc + 1)) = some nx → Adv Q sys L Y m₀ t ρ m q nx := by
      intro h
      unfold qjump.one at h
      split at h
      · cases h
      rename_i hf
      have hf := no_frames hr.rel (by simpa using hf)
      split at h
      · rename_i hm
        cases h
        cases he : jccV w c (a.ev ρ) (b.ev ρ) with
        | false => exact .inr (.inr (go false _ t he rfl rfl))
        | true => exact .inr (.inl ⟨_, hstep, rfl, by rw [he]; exact hm, hf, hr.rel.psz⟩)
      · split at h
        · rename_i hm
          cases h
          cases he : jccV w c (a.ev ρ) (b.ev ρ) with
          | true => exact .inr (.inr (go true _ t he rfl rfl))
          | false => exact .inr (.inl ⟨_, hstep, rfl, by rw [he]; exact hm, hf, hr.rel.psz⟩)
        · cases h
    dsimp only at h
    split at h
    · rename_i w' c' a' b' y n
      split at h
      · rename_i hk
        have hk := asksIn_sound hk ρ
        cases h
        cases he : jccV w c (a.ev ρ) (b.ev ρ) with
        | true => exact .inl (go true _ y he rfl (by simp [gtree, hk, he]))
        | false => exact .inr (go false _ n he rfl (by simp [gtree, hk, he]))
      · rename_i hk
        have hk := asksIn_sound hk ρ
        cases h
        cases he : jccV w c (a.ev ρ) (b.ev ρ) with
        | true => exact .inl (go true _ n he rfl (by simp [gtree, hk, he]))
        | false => exact .inr (go false _ y he rfl (by simp [gtree, hk, he]))
      · exact single h
    · exact single h
  · cases h

/-- **One instruction of the code.** -/
theorem qstep_sound (hg : Q.cfg.enableStackFrameGaps = false) (hY : Y.wf L = true) {s : QSt} {t : GTree} {nx : QNext} {ρ : Vals} {m : GuestMem} {q : VmState} (h : qstep Q L Y s t = some nx)
    (hlt : ¬ s.st.pc ≥ Q.numSlots) (hn : ρ.size = s.st.n) (hr : QRel L Y m₀ s ρ m q) (hc : 0 < q.cu) : Adv Q sys L Y m₀ t ρ m q nx := by
  unfold qstep at h
  split at h
  · cases h
  rename_i hap
  have hap : s.st.apartFrom Y t = true := by simpa using hap
  split at h
  · rename_i σ' t' hk
    have hG := kstep_sound (sys := sys) (m := m) hg hk hn
    have hns := kstep_notcall hk
    rcases hG with hG | ⟨ρ', m', f1, f2, -, f3, fs, f4⟩
    · have hst : Stops Q sys q := by
        obtain ⟨c, z, h1, h2, h3⟩ := hG.2 q hc hr.rel
        exact ⟨c, z, h1, h2, h3⟩
      split at h
      · cases h; exact .inl hst
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        exact .inl hst
      · cases h
    · obtain ⟨q', g1, -, g3⟩ := f4 q hc hr.rel
      have hd : SameData q q' := step_data g1 (by rw [hr.rel.pc]; exact hns)
      split at h
      · rename_i hso
        cases h
        have hm : q'.mem = q.mem := by
          cases hi : Q.insns[s.st.pc]! with
          | none =>
            unfold kstep at hk
            rw [ite_eq_right hlt, hi] at hk; cases hk
          | some i =>
            rw [hi] at hso
            exact step_mem g1 (by rw [hr.rel.pc]; exact hi) (fun x e => hns x (by rw [hi, e])) (storeOf_none hso)
        exact .inr (.inr ⟨q', ρ', m', g1, hd, f1, f2, hr.keep f3 g3 hm (hr.blank_after hap fs)⟩)
      · rename_i w a x hso
        rw [Option.map_eq_some_iff] at h
        obtain ⟨s', hs', rfl⟩ := h
        rw [Option.bind_eq_some_iff] at hso
        obtain ⟨i, hi, hso⟩ := hso
        obtain ⟨-, x1, x2⟩ := step_store hg g1 (by rw [hr.rel.pc]; exact hi) hr.rel hso
        obtain ⟨k1, k2⟩ := store_sound hY hr f3 hs' x1 x2 g3 (hr.blank_after hap fs)
        exact .inr (.inr ⟨q', ρ', m', g1, hd, f1, by rw [k2]; exact f2, k1⟩)
      · cases h
  · rename_i σ₁ t₁ σ₂ t₂ hk
    cases h
    have hG := kstep_sound (sys := sys) (m := m) hg hk hn
    have hns := kstep_notcall hk
    have hso : ∀ i, Q.insns[s.st.pc]! = some i → ∀ σ, storeOf σ i = none := by
      intro i hi σ
      unfold kstep at hk
      rw [ite_eq_right hlt, hi] at hk
      dsimp only at hk
      cases i <;> first
        | rfl
        | (simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at hk)
    have one : ∀ σ' t', Follow Q sys L s.st σ' t t' ρ m → Goes Q sys L Y m₀ t ρ m q { s with st := σ' } t' := by
      intro σ' t' ⟨ρ', m', f1, f2, _, f3, fs, f4⟩
      obtain ⟨q', g1, -, g3⟩ := f4 q hc hr.rel
      have hm : q'.mem = q.mem := by
        cases hi : Q.insns[s.st.pc]! with
        | none =>
          unfold kstep at hk
          rw [ite_eq_right hlt, hi] at hk; cases hk
        | some i => exact step_mem g1 (by rw [hr.rel.pc]; exact hi) (fun x e => hns x (by rw [hi, e])) (hso i hi)
      exact ⟨q', ρ', m', g1, step_data g1 (by rw [hr.rel.pc]; exact hns), f1, f2, hr.keep f3 g3 hm (hr.blank_after hap fs)⟩
    exact hG.imp (one _ _) (one _ _)
  · cases h
  · exact qjump_sound h hn hr hc hlt

theorem qstep_in {s : QSt} {t : GTree} {nx : QNext} (h : qstep Q L Y s t = some nx) : ¬ s.st.pc ≥ Q.numSlots := by
  intro hge
  have hk : kstep Q L s.st t = none := by unfold kstep; rw [ite_eq_left hge]
  unfold qstep at h
  split at h
  · cases h
  rw [hk] at h
  dsimp only at h
  unfold qjump at h
  rw [ite_eq_left hge] at h
  cases h

/-! ## The three instructions of a pair -/

theorem run_step {N : Nat} {q z : VmState} {c : ExitCode} (h : runFuel Q sys N q = .halt c z) :
    (c ≠ .ok ∧ z.mem = q.mem) ∨ ∃ n, N = n + 1 ∧ 0 < q.cu ∧ (stepInsn Q sys q = .halt c z ∨ ∃ q', stepInsn Q sys q = .cont q' ∧ runFuel Q sys n q' = .halt c z) := by
  cases N with
  | zero => cases h; exact .inl ⟨by decide, rfl⟩
  | succ n =>
    rw [runFuel] at h
    by_cases hc : 0 < q.cu
    · refine .inr ⟨n, rfl, hc, ?_⟩
      cases hs : stepInsn Q sys q with
      | halt c' z' => rw [hs] at h; cases h; exact .inl rfl
      | cont q' => rw [hs] at h; exact .inr ⟨q', rfl, h⟩
    · have hc : q.cu ≤ 0 := by
        rw [Int64.le_iff_toInt_le]
        rw [Int64.lt_iff_toInt_lt] at hc
        omega
      rw [stepInsn, ite_eq_left hc] at h
      cases h; exact .inl ⟨by decide, rfl⟩

/-- Where the code gives up it does so. -/
theorem miss_run {q z : VmState} {c : ExitCode} {N : Nat} (hm : missAt Q q.pc = true) (hf : q.frames = #[]) (hs : q.regs.size = 11) (h : runFuel Q sys N q = .halt c z) :
    z.mem = q.mem ∧ ¬ (c = .ok ∧ z.getReg 0 = 1) := by
  unfold missAt at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  rcases run_step h with ⟨k1, k2⟩ | ⟨n, rfl, hc, k⟩
  · exact ⟨k2, fun e => k1 e.1⟩
  have e1 : stepInsn Q sys q = .cont { q.setReg 0 0 with cu := q.cu - 1, pc := q.pc + 1 } := by
    unfold stepInsn
    rw [ite_eq_right (not_le_zero hc), ite_eq_right (by omega), h2]; rfl
  rw [e1] at k
  rcases k with k | ⟨q', k, h⟩
  · cases k
  cases k
  rcases run_step h with ⟨k1, k2⟩ | ⟨n, rfl, hc, k⟩
  · exact ⟨k2, fun e => k1 e.1⟩
  have e2 : stepInsn Q sys { q.setReg 0 0 with cu := q.cu - 1, pc := q.pc + 1 } = .halt .ok { q.setReg 0 0 with cu := q.cu - 1 - 1, pc := q.pc + 1 } := by
    unfold stepInsn
    rw [ite_eq_right (not_le_zero hc), ite_eq_right (by dsimp only; omega)]
    dsimp only
    rw [h3]
    dsimp only
    rw [ite_eq_right (by simp [VmState.setReg, hf])]
  rw [e2] at k
  rcases k with k | ⟨q', k, h⟩
  · cases k
    refine ⟨rfl, fun e => ?_⟩
    have := e.2
    simp [VmState.getReg, VmState.setReg, hs] at this
  · cases k

theorem ldx_step (hg : Q.cfg.enableStackFrameGaps = false) {q : VmState} {w : MemWidth} {d r : Reg} {off : Int16} (hc : 0 < q.cu) (hlt : ¬ q.pc ≥ Q.numSlots)
    (hi : Q.insns[q.pc]! = some (.ldx w d r off)) : (∀ v, q.mem.load w (q.getReg r + offV off) = some v → stepInsn Q sys q = .cont { q.setReg d v with cu := q.cu - 1, pc := q.pc + 1 }) ∧
      (q.mem.load w (q.getReg r + offV off) = none → ∃ c z, stepInsn Q sys q = .halt c z ∧ c ≠ .ok ∧ z.mem = q.mem) := by
  refine ⟨fun v hv => ?_, fun hv => ?_⟩
  all_goals
    unfold stepInsn
    rw [ite_eq_right (not_le_zero hc), ite_eq_right hlt, hi]
    simp only [VmState.getReg, offV] at hv ⊢
    rw [load_cfg hg, hv]
  · rfl
  · exact ⟨_, _, rfl, by decide, rfl⟩

theorem stx_step (hg : Q.cfg.enableStackFrameGaps = false) {q : VmState} {w : MemWidth} {d r : Reg} {off : Int16} (hc : 0 < q.cu) (hlt : ¬ q.pc ≥ Q.numSlots)
    (hi : Q.insns[q.pc]! = some (.stx w d r off)) {m' : GuestMem} (hv : q.mem.store w (q.getReg d + offV off) (q.getReg r) = some m') :
    stepInsn Q sys q = .cont { q with mem := m', cu := q.cu - 1, pc := q.pc + 1 } := by
  unfold stepInsn
  rw [ite_eq_right (not_le_zero hc), ite_eq_right hlt, hi]
  simp only [VmState.getReg, offV] at hv ⊢
  rw [store_cfg hg, hv]; rfl

/-- The memory is good all along, and behind the three instructions the notes hold. -/
theorem qlog_sound (hg : Q.cfg.enableStackFrameGaps = false) (hY : Y.wf L = true) {s s' : QSt} {ρ : Vals} {m : GuestMem} {q z : VmState} {c : ExitCode} {N : Nat} (h : qlog Q L Y s = some s')
    (hr : QRel L Y m₀ s ρ m q) (hrun : runFuel Q sys N q = .halt c z) :
    (c ≠ .ok ∧ Undoable L Y m₀ z.mem) ∨ ∃ q' n, N = n + 3 ∧ runFuel Q sys n q' = .halt c z ∧ SameData q q' ∧ QRel L Y m₀ s' ρ m q' ∧ s'.st.n = s.st.n := by
  unfold qlog at h
  split at h
  rotate_left
  · cases h
  rename_i hlt
  split at h
  rotate_left
  · cases h
  rename_i i0 i1 i2
  unfold qpair at h
  split at h
  · cases h
  rename_i hf
  split at h
  rotate_left
  · cases h
  rename_i d r off r₁ d' off₁ r₂ b off₂
  split at h
  rotate_left
  · cases h
  rename_i a l u hb hspan
  split at h
  rotate_left
  · cases h
  rename_i hcond
  obtain ⟨hd, rfl, n1, n2, n3, ha, ht1, ht0, hown⟩ := hcond
  rw [Option.map_eq_some_iff] at h
  obtain ⟨s₁, hp, rfl⟩ := h
  obtain ⟨es, hJ, ht, hl⟩ := hr.jnl.resolve_left hf
  obtain ⟨rfl, hk, h0, haw⟩ := pair_sound hr.rel.bnds hp ht
  obtain ⟨t0, t1⟩ := top_at hY ht hk
  have K := hr.rel
  -- the registers
  have eb := (K.reg' b _ hb).2
  have ea := ((K.reg' r).plus (offV off) _ ha).2
  have e1 := ((K.reg' r₁).plus (offV off₁) _ ht1).2
  have e0 := ((K.reg' r₂).plus (offV off₂) _ ht0).2
  rw [t1] at e1; rw [t0] at e0
  have other : ∀ (q : VmState) (x : Reg) (v : UInt64), x ≠ d' → (q.setReg d' v).getReg x = q.getReg x := by
    intro q x v hx
    have hx : d'.toNat ≠ x.toNat := fun e => hx (UInt8.toNat_inj.mp e.symm)
    simp only [VmState.getReg, VmState.setReg, Array.set!_eq_setIfInBounds]
    by_cases hs : x.toNat < q.regs.size
    · rw [getElem!_pos (q.regs.setIfInBounds d'.toNat v) x.toNat (by simpa using hs), getElem!_pos q.regs x.toNat hs, Array.getElem_setIfInBounds_ne (h := hx)]
    · rw [getElem!_neg (q.regs.setIfInBounds d'.toNat v) x.toNat (by simpa using hs), getElem!_neg q.regs x.toNat hs]
  -- the load
  rcases run_step hrun with ⟨k1, k2⟩ | ⟨n, rfl, hc, k⟩
  · exact .inl ⟨k1, by rw [k2]; exact K.world, .inr ⟨es, by rw [k2]; exact hJ⟩⟩
  have s0 := ldx_step (sys := sys) hg hc (by rw [K.pc]; omega) (by rw [K.pc]; exact i0)
  rw [show q.getReg r + offV off = a.ev ρ from ea] at s0
  cases hv : q.mem.load .b8 (a.ev ρ) with
  | none =>
    obtain ⟨c', z', w1, w2, w3⟩ := s0.2 hv
    rw [w1] at k
    rcases k with k | ⟨_, k, _⟩ <;> cases k
    exact .inl ⟨w2, by rw [w3]; exact K.world, .inr ⟨es, by rw [w3]; exact hJ⟩⟩
  | some v =>
  rw [s0.1 v hv] at k
  rcases k with k | ⟨q₁, k, hrun⟩
  · cases k
  cases k
  -- the second word
  rcases run_step hrun with ⟨k1, k2⟩ | ⟨n, rfl, hc, k⟩
  · exact .inl ⟨k1, by rw [k2]; exact K.world, .inr ⟨es, by rw [k2]; exact hJ⟩⟩
  have own1 := (Lay.at_spec hY (i := 2 * es.length + 1) (by omega)).2
  have own0 := (Lay.at_spec hY (i := 2 * es.length) (by omega)).2
  obtain ⟨m₁, hm1⟩ := writable_own (v := v) (w := .b8) K.world own1
  have dv : (q.setReg d' v).getReg d' = v := by
    simp only [VmState.getReg, VmState.setReg, Array.set!_eq_setIfInBounds]
    rw [getElem!_pos _ _ (by simp [K.psz]; omega)]; simp
  have s1 := stx_step (sys := sys) (q := { q.setReg d' v with cu := q.cu - 1, pc := q.pc + 1 }) (m' := m₁) hg hc (by dsimp only; rw [K.pc]; omega) (by dsimp only; rw [K.pc]; exact i1) (by
    show q.mem.store .b8 ((q.setReg d' v).getReg r₁ + offV off₁) ((q.setReg d' v).getReg d') = _
    rw [other q r₁ v n1, dv, show q.getReg r₁ + offV off₁ = _ from e1]; exact hm1)
  rw [s1] at k
  rcases k with k | ⟨q₂, k, hrun⟩
  · cases k
  cases k
  have hJ1 : Jnl L Y m₀ es m₁ := hJ.half hY hk hm1
  -- the first word
  rcases run_step hrun with ⟨k1, k2⟩ | ⟨n, rfl, hc, k⟩
  · exact .inl ⟨k1, by rw [k2]; exact K.world.same (store_lay hm1), .inr ⟨es, by rw [k2]; exact hJ1⟩⟩
  have hW1 : World L m₁ := K.world.same (store_lay hm1)
  obtain ⟨m₂, hm2⟩ := writable_own (v := a.ev ρ) (w := .b8) hW1 own0
  have s2 := stx_step (sys := sys) (q := { q.setReg d' v with mem := m₁, cu := q.cu - 1 - 1, pc := q.pc + 1 + 1 }) (m' := m₂) hg hc (by dsimp only; rw [K.pc]; omega)
    (by dsimp only; rw [K.pc]; exact i2) (by
    show m₁.store .b8 ((q.setReg d' v).getReg r₂ + offV off₂) ((q.setReg d' v).getReg b) = _
    rw [other q r₂ v n2, other q b v n3, show q.getReg r₂ + offV off₂ = _ from e0, eb]; exact hm2)
  rw [s2] at k
  rcases k with k | ⟨q₃, k, hrun⟩
  · cases k
  cases k
  refine .inr ⟨_, n, rfl, hrun, ⟨rfl, rfl⟩, ?_, rfl⟩
  have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
  have p1 := (Lay.at_spec hY (i := 2 * es.length + 1) (by omega)).1
  have p0 := (Lay.at_spec hY (i := 2 * es.length) (by omega)).1
  -- the word that is saved is not in the journal
  have la : m₁.load .b8 (a.ev ρ) = some v := by
    rw [load_after_apart hm1 (by unfold Lay.jEnd at haw; omega)]; exact hv
  have lv : m₁.load .b8 (Y.at (2 * es.length + 1)) = some v := by
    have := load_after_self hm1
    rwa [and_top_of_le (by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt_succ (UInt64.toNat_lt _))] at this
  have hJ2 := hJ1.full hY hW1.apart hk h0 haw lv la hm2
  obtain ⟨b1, b2⟩ := span_sound K.bnds hspan
  rw [t0] at b1 b2
  have hM : MemRel (fun x => (Y.at (2 * es.length)).toNat ≤ x ∧ x < (Y.at (2 * es.length)).toNat + 16) m₂ q.mem := by
    have x1 := (store_rel hm1).mono (T := fun x => (Y.at (2 * es.length)).toNat ≤ x ∧ x < (Y.at (2 * es.length)).toNat + 16) fun x hx => ⟨by omega, by omega⟩
    exact x1.store_left hm2 fun i hi => ⟨by omega, by omega⟩
  obtain ⟨z1, z2, z3⟩ := spoil0_sound (τ := s.st) K.bnds (s.top, 16)
  dsimp only at z2 z3
  rw [t0] at z2 z3
  refine ⟨?_, Vl.ok_plus _ hr.top, .inr ⟨_, hJ2, ?_, fun x hx => ?_⟩, hr.blank⟩
  · refine
      { pc := by show q.pc + 1 + 1 + 1 = s.st.pc + 3; rw [K.pc]
        vars := K.vars
        psz := by simp [VmState.setReg, K.psz]
        ssz := by simp [KSt.set, KSt.spoil0, KSt.spill, K.ssz]
        regs := regs_set K.regs K.psz K.ssz (by omega) (fun _ h => nomatch h)
        frames := K.frames
        units := fun _ h => nomatch h
        cells := fun c hc => ?_
        mem := ?_
        bnds := K.bnds
        world := hW1.same (store_lay hm2)
        own := fun x hx => ?_
        zero := fun x hx => ?_ }
    · obtain ⟨c1, c2⟩ := z2 c hc
      have C := K.cells c c1
      exact ⟨C.a, C.x, by dsimp only; rw [hM.load c.w _ fun i hi hx => c2 i hi hx]; exact C.eq⟩
    · have hk := K.mem.mono (T := InStale (spillIn s.st.stale l (u + 16))) fun x hx => spill_sub (.inl hx)
      have hk := hk.store_left hm1 fun i hi => spill_sub (.inr ⟨by omega, by omega⟩)
      exact hk.store_left hm2 fun i hi => spill_sub (.inr ⟨by omega, by omega⟩)
    · exact (spill_in hx).elim (K.own x) fun H => Lims.own_addr hown H.1 (by omega)
    · obtain ⟨c1, c2⟩ := z3 x hx
      intro ix i hi he
      rw [hM.byte ix i hi (by rw [he]; exact c2)]
      have e := hM.lay.reg ix
      exact K.zero x c1 ix i (by rw [← e.2.1]; exact hi) (by rw [← e.1]; exact he)
  · dsimp only
    have hY' := Lay.wf_end hY
    unfold Lay.jEnd at hY'
    rw [Vl.ev_plus, UInt64.toNat_add, ht, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    simp; omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨(K.reg' b _ hb).1, (_, _), List.mem_append_right _ (List.mem_singleton_self _), rfl, h0⟩
    · obtain ⟨x1, e, he, e1, e2⟩ := hl x hx
      exact ⟨x1, e, List.mem_append_left _ he, e1, e2⟩

end
end Trjitt.Decompile.Kind
