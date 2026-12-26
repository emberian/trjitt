-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCodeCall

/-!
# What the code of a graph is worth

`QFollows.sound`: code that follows a graph (`QTracks`, node by node) whose answers are a program's. If a run of the code ends with `r0 = 1`, the program
ends well from the same start, with the value and the units that the code left in their words, and the code has left the accounts as the program
does. However a run ends, the journal takes the accounts back to the start (`Undoable`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {Q : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {Y : Lay} {m₀ : GuestMem} {C : CallSpec} {A : Array QSt}

/-! ## Along a tree -/

/-- How a run of the code that ended as `c`, `z` went through the tree `t`: it ended there, or got to a node, or through a call to a node. -/
inductive Walk (Q : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (C : CallSpec) (Y : Lay) (m₀ : GuestMem) (A : Array QSt) (t : GTree) (ρ : Vals) (m : GuestMem) (q : VmState) (N : Nat) (c : ExitCode)
    (z : VmState) (moved : Bool) : Prop
  | ends : Undoable L Y m₀ z.mem → (c = .ok → z.getReg 0 = 1 → ∃ r u m', gtree Q.version t ρ m = some (.done r u m') ∧ u.toNat < 2 ^ 63 ∧ z.mem.load .b8 Y.ret = some r ∧
      z.mem.load .b8 Y.units = some u ∧ SameData q z ∧ MemRel (InStale ((Y.jnl.toNat, Y.jEnd) :: Y.own)) z.mem m') → Walk Q sys L C Y m₀ A t ρ m q N c z moved
  | jump {j ρ' m' r q' n} : gtree Q.version t ρ m = some (.jump j ρ' m') → A[j]? = some r → QRel L Y m₀ r ρ' m' q' → SameData q q' → n + (if moved then 0 else 1) ≤ N →
      runFuel Q (metered (veiled sys C Y) Y.units) n q' = .halt c z → Walk Q sys L C Y m₀ A t ρ m q N c z moved
  | call {h rs u j args ρ' m' g r q' n} : gtree Q.version t ρ m = some (.call h rs u j args ρ' m') → u.toNat < 2 ^ 63 → sys h (seen rs u m' q.returnData q.returnProgramId) = .cont g →
      A[j]? = some r → QRel L Y m₀ r (args.map (·.ev ((ρ'.push g.regs[0]!).push g.cu.toUInt64))) g.mem q' → q'.returnData = g.returnData → q'.returnProgramId = g.returnProgramId → n < N →
      runFuel Q (metered (veiled sys C Y) Y.units) n q' = .halt c z → Walk Q sys L C Y m₀ A t ρ m q N c z moved

/-- Steps in front. -/
theorem Walk.back {t t' : GTree} {ρ ρ' : Vals} {m m' : GuestMem} {q q' : VmState} {N n : Nat} {c : ExitCode} {z : VmState} {moved : Bool} (h : Walk Q sys L C Y m₀ A t' ρ' m' q' n c z true)
    (ht : gtree Q.version t ρ m = gtree Q.version t' ρ' m') (hd : SameData q q') (hn : n < N) : Walk Q sys L C Y m₀ A t ρ m q N c z moved := by
  have tr : ∀ {z}, SameData q' z → SameData q z := fun h => ⟨h.1.trans hd.1, h.2.trans hd.2⟩
  cases h with
  | ends h1 h2 =>
    refine .ends h1 fun a b => ?_
    obtain ⟨r, u, m1, k1, k2, k3, k4, k5, k6⟩ := h2 a b
    exact ⟨r, u, m1, ht.trans k1, k2, k3, k4, tr k5, k6⟩
  | jump k1 k2 k3 k4 k5 k6 => exact .jump (ht.trans k1) k2 k3 (tr k4) (by split <;> simp at k5 <;> omega) k6
  | call k1 k2 k3 k4 k5 k6 k7 k8 k9 => exact .call (ht.trans k1) k2 (by rw [← hd.1, ← hd.2]; exact k3) k4 k5 k6 k7 (by omega) k9

theorem Walk.lost {t : GTree} {ρ : Vals} {m : GuestMem} {q : VmState} {N : Nat} {c : ExitCode} {z : VmState} {moved : Bool} (h : Undoable L Y m₀ z.mem) (hn : ¬ (c = .ok ∧ z.getReg 0 = 1)) :
    Walk Q sys L C Y m₀ A t ρ m q N c z moved := .ends h fun a b => (hn ⟨a, b⟩).elim

/-- An operation that is left out does not fail. -/
theorem idle_sound {o : GOp} (h : idle L o = true) {ρ : Vals} {m : GuestMem} (hW : World L m) (ver : Version) : ∃ v, gop ver ρ m o = some (ρ.push v, m) := by
  cases o with
  | alu w32 imm op a b =>
    obtain ⟨v, hv⟩ := calm_sound h ver w32 imm (a.ev ρ) (b.ev ρ)
    exact ⟨v, by simp only [gop, hv, Option.map_some]⟩
  | endian e a => exact ⟨_, rfl⟩
  | load w a =>
    cases a with
    | k c =>
      obtain ⟨m', hs⟩ := writable_own (v := 0) (w := w) hW h
      obtain ⟨ix, o, hp, -⟩ := store_place hs
      exact ⟨_, by simp only [gop, Vl.ev]; rw [load_place, hp]; rfl⟩
    | v i c => cases h
  | store w a x => cases h

theorem qdone_sound {s : QSt} {ρ : Vals} {m : GuestMem} {q z : VmState} {t : GTree} {N : Nat} {c : ExitCode} {moved : Bool} (h : qdone Q Y s t = true) (hr : QRel L Y m₀ s ρ m q)
    (hrun : runFuel Q (metered (veiled sys C Y) Y.units) N q = .halt c z) : Walk Q sys L C Y m₀ A t ρ m q N c z moved := by
  have K := hr.rel
  unfold qdone at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  unfold qends at h
  split at h
  · rename_i r u
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, hst⟩, h7⟩ := h
    rcases run_step hrun with ⟨k1, k2⟩ | ⟨n, rfl, hc, k⟩
    · exact .lost (by rw [k2]; exact hr.undo) fun e => k1 e.1
    have hf := no_frames K h3
    have e1 : stepInsn Q (metered (veiled sys C Y) Y.units) q = .halt .ok { q with cu := q.cu - 1 } := by
      unfold stepInsn
      rw [ite_eq_right (not_le_zero hc), ite_eq_right (by rw [K.pc]; omega), K.pc, h2]
      dsimp only
      rw [ite_eq_right (by simp [hf])]
    rw [e1] at k
    rcases k with k | ⟨_, k, _⟩ <;> cases k
    split at h7
    · rename_i l u' hs
      rw [decide_eq_true_eq] at h7
      have := (span_sound K.bnds hs).2
      have hsub : ∀ a, InStale s.st.stale a → InStale ((Y.jnl.toNat, Y.jEnd) :: Y.own) a := by
        intro a ⟨x, hx, ha1, ha2⟩
        have hx' := List.all_eq_true.mp hst x hx
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hx'
        rcases hx' with hemp | ⟨o, ho, ho1, ho2⟩
        · omega
        · exact ⟨o, ho, by omega, by omega⟩
      exact .ends hr.undo fun _ _ => ⟨_, _, m, rfl, by omega, (find_sound K.cells h5).2, (find_sound K.cells h6).2, ⟨rfl, rfl⟩, K.mem.mono hsub⟩
    · cases h7
  · cases h

/-- **The code follows the tree** from what the notes say. The Boolean: at least one instruction since the node. Code that was
written with its notes has it by construction (`KindScribe.lean`). -/
inductive QTracks (Q : VerifiedProgram) (L : Lims) (C : CallSpec) (Y : Lay) (A : Array QSt) : Bool → QSt → GTree → Prop
  /-- The code gives up. -/
  | lost {mv s t} : missAt Q s.st.pc = true → s.st.frames.isEmpty = true → QTracks Q L C Y A mv s t
  | arrive {s j args r} : A[j]? = some r → qentails Y s r args = true → QTracks Q L C Y A true s (.jump j args)
  | call {mv s h regs u j args} : qready Q L C Y s h regs u = true → QTracks Q L C Y A true (s.after Y C h) (.jump j args) → QTracks Q L C Y A mv s (.call h regs u j args)
  | done {mv s t} : qdone Q Y s t = true → QTracks Q L C Y A mv s t
  | one {mv s t s' t'} : qstep Q L Y s t = some (.one s' t') ∨ qjump Q s t = some (.one s' t') → QTracks Q L C Y A true s' t' → QTracks Q L C Y A mv s t
  | two {mv s t s₁ t₁ s₂ t₂} : qstep Q L Y s t = some (.two s₁ t₁ s₂ t₂) ∨ qjump Q s t = some (.two s₁ t₁ s₂ t₂) → QTracks Q L C Y A true s₁ t₁ → QTracks Q L C Y A true s₂ t₂ →
      QTracks Q L C Y A mv s t
  | log {mv s t s'} : qlog Q L Y s = some s' → QTracks Q L C Y A true s' t → QTracks Q L C Y A mv s t
  /-- An operation whose value nobody needs. -/
  | idle {mv s o t} : idle L o = true → QTracks Q L C Y A mv { s with st := { s.st with n := s.st.n + 1 } } t → QTracks Q L C Y A mv s (.op o t)

theorem qjump_in {s : QSt} {t : GTree} {nx : QNext} (h : qjump Q s t = some nx) : ¬ s.st.pc ≥ Q.numSlots := by
  intro hge; unfold qjump at h; rw [ite_eq_left hge] at h; cases h

/-- **A tree**: how a run of its code went through it. -/
theorem qtracks_sound (hg : Q.cfg.enableStackFrameGaps = false) (hC : Obeys sys C) (hY : Y.wf L = true) (hA : ∀ (j : Nat) (r : QSt), A[j]? = some r → r.wf L = true) {c : ExitCode} {z : VmState}
    {mv : Bool} {s : QSt} {t : GTree} (h : QTracks Q L C Y A mv s t) : ∀ (ρ : Vals) (m : GuestMem) (q : VmState) (N : Nat), QRel L Y m₀ s ρ m q →
      runFuel Q (metered (veiled sys C Y) Y.units) N q = .halt c z → Walk Q sys L C Y m₀ A t ρ m q N c z mv := by
  -- one instruction, and what comes behind it
  have next : ∀ {mv : Bool} {t : GTree} {ρ : Vals} {m : GuestMem} {q : VmState} {N : Nat} {s' : QSt} {t' : GTree} (N' : Nat), N = N' + 1 → (stepInsn Q (metered (veiled sys C Y) Y.units) q = .halt c z ∨
      ∃ q', stepInsn Q (metered (veiled sys C Y) Y.units) q = .cont q' ∧ runFuel Q (metered (veiled sys C Y) Y.units) N' q' = .halt c z) → Goes Q (metered (veiled sys C Y) Y.units) L Y m₀ t ρ m q s' t' →
      (∀ (ρ : Vals) (m : GuestMem) (q : VmState) (N : Nat), QRel L Y m₀ s' ρ m q → runFuel Q (metered (veiled sys C Y) Y.units) N q = .halt c z → Walk Q sys L C Y m₀ A t' ρ m q N c z true) →
      Walk Q sys L C Y m₀ A t ρ m q N c z mv := by
    intro mv t ρ m q N s' t' N' hN k ⟨q', ρ', m', g1, g2, g3, _, g5⟩ ih
    rw [g1] at k
    rcases k with k | ⟨_, k, hrun⟩ <;> cases k
    exact (ih ρ' m' q' N' g5 hrun).back g3 g2 (by omega)
  have step : ∀ {s : QSt} {t : GTree} {nx : QNext} {ρ : Vals} {m : GuestMem} {q : VmState}, qstep Q L Y s t = some nx ∨ qjump Q s t = some nx → QRel L Y m₀ s ρ m q → 0 < q.cu →
      Adv Q (metered (veiled sys C Y) Y.units) L Y m₀ t ρ m q nx := by
    intro s t nx ρ m q h hr hc
    rcases h with h | h
    · exact qstep_sound hg hY h (qstep_in h) hr.rel.vars hr hc
    · exact qjump_sound h hr.rel.vars hr hc (qjump_in h)
  induction h with
  | lost h1 h2 =>
    intro ρ m q N hr hrun
    obtain ⟨k1, k2⟩ := miss_run (by rw [hr.rel.pc]; exact h1) (no_frames hr.rel h2) hr.rel.psz hrun
    exact .lost (by rw [k1]; exact hr.undo) k2
  | arrive hr' h =>
    intro ρ m q N hr hrun
    exact .jump rfl hr' (qentails_sound hY (hA _ _ hr') h hr) ⟨rfl, rfl⟩ (by simp) hrun
  | call h _ ih =>
    intro ρ m q N hr hrun
    rcases run_step hrun with ⟨k1, k2⟩ | ⟨N', rfl, hc, k⟩
    · exact .lost (by rw [k2]; exact hr.undo) fun e => k1 e.1
    rcases qready_sound hC hY h hr hc with ⟨c', z', h1, h2, h3⟩ | ⟨q', g, h1, h2, h3, h5, h6, h7⟩
    · rw [h1] at k
      rcases k with k | ⟨_, k, _⟩ <;> cases k
      exact .lost h3 fun e => h2 e.1
    · rw [h1] at k
      rcases k with k | ⟨_, k, hrun⟩ <;> cases k
      cases ih _ _ _ _ h7 hrun with
      | ends w1 w2 =>
        refine .lost w1 fun e => ?_
        obtain ⟨_, _, _, w, _⟩ := w2 e.1 e.2
        simp [gtree] at w
      | jump w1 w2 w3 w4 w5 w6 =>
        simp only [gtree, Option.some.injEq, Res.jump.injEq] at w1
        obtain ⟨rfl, rfl, rfl⟩ := w1
        exact .call rfl h2 h3 w2 w3 (w4.1.trans h5) (w4.2.trans h6) (by simp at w5; omega) w6
      | call w1 => simp [gtree] at w1
  | done h => exact fun ρ m q N hr hrun => qdone_sound h hr hrun
  | one hs _ ih =>
    intro ρ m q N hr hrun
    rcases run_step hrun with ⟨k1, k2⟩ | ⟨N', hN, hc, k⟩
    · exact .lost (by rw [k2]; exact hr.undo) fun e => k1 e.1
    rcases step hs hr hc with ⟨c', z', w1, w2, w3⟩ | ⟨q', w1, w2, w3, w4, hsz⟩ | g
    · rw [w1] at k
      rcases k with k | ⟨_, k, _⟩ <;> cases k
      exact .lost (by rw [w3]; exact hr.undo) fun e => w2 e.1
    · rw [w1] at k
      rcases k with k | ⟨_, k, hrun⟩ <;> cases k
      obtain ⟨k1, k2⟩ := miss_run w3 w4 hsz hrun
      exact .lost (by rw [k1, w2]; exact hr.undo) k2
    · exact next N' hN k g ih
  | two hs _ _ ih₁ ih₂ =>
    intro ρ m q N hr hrun
    rcases run_step hrun with ⟨k1, k2⟩ | ⟨N', hN, hc, k⟩
    · exact .lost (by rw [k2]; exact hr.undo) fun e => k1 e.1
    rcases step hs hr hc with g | g
    · exact next N' hN k g ih₁
    · exact next N' hN k g ih₂
  | log hs _ ih =>
    intro ρ m q N hr hrun
    rcases qlog_sound hg hY hs hr hrun with ⟨k1, k2⟩ | ⟨q', N', hN, hrun, g1, g2, -⟩
    · exact .lost k2 fun e => k1 e.1
    · exact (ih ρ m q' N' g2 hrun).back rfl g1 (by omega)
  | @idle mv s o t hi _ ih =>
    intro ρ m q N hr hrun
    have K := hr.rel
    obtain ⟨v, hv⟩ := idle_sound (ρ := ρ) hi (K.world.same K.mem.lay.symm) Q.version
    have e : gtree Q.version (.op o t) ρ m = gtree Q.version t (ρ.push v) m := by simp only [gtree, hv, Option.bind_some]
    have := ih (ρ.push v) m q N (hr.keep (.push ρ v) (K.push v) rfl hr.blank) hrun
    cases this with
    | ends h1 h2 => exact .ends h1 (by rw [e]; exact h2)
    | jump k1 k2 k3 k4 k5 k6 => exact .jump (e.trans k1) k2 k3 k4 k5 k6
    | call k1 k2 k3 k4 k5 k6 k7 k8 k9 => exact .call (e.trans k1) k2 k3 k4 k5 k6 k7 k8 k9

/-! ## Along the graph -/

theorem gseg_mono {ver : Version} {G : Graph} : ∀ {f f' j : Nat} {ρ : Vals} {m : GuestMem} {res : Res}, gseg ver G f j ρ m = some res → f ≤ f' → gseg ver G f' j ρ m = some res
  | 0, _, _, _, _, _, h, _ => by simp [gseg] at h
  | f + 1, 0, _, _, _, _, _, hf => by omega
  | f + 1, f' + 1, j, ρ, m, res, h, hf => by
    unfold gseg at h ⊢
    split at h
    · exact gseg_mono h (by omega)
    · exact h

theorem grun_mono {ver : Version} {G : Graph} {f f' : Nat} (hf : f ≤ f') : ∀ {n j : Nat} {ρ : Vals} {m : GuestMem} {rd rp : ByteArray} {out : Outcome},
    grun ver sys G f n j ρ m rd rp = some out → grun ver sys G f' n j ρ m rd rp = some out
  | 0, _, _, _, _, _, _, h => by simp [grun] at h
  | n + 1, j, ρ, m, rd, rp, out, h => by
    unfold grun at h ⊢
    cases hs : gseg ver G f j ρ m with
    | none => rw [hs] at h; cases h
    | some res =>
      rw [gseg_mono hs hf]
      rw [hs] at h
      cases res with
      | jump => cases h
      | done => exact h
      | call c rs u j' args ρ' m' =>
        dsimp only at h ⊢
        split at h
        · rename_i hu
          rw [ite_eq_left hu]
          split at h
          · rename_i g hg
            exact grun_mono hf h
          · cases h
        · cases h

/-- What the code leaves is what the graph gives. -/
structure Left (L : Lims) (Y : Lay) (out : Outcome) (z : VmState) : Prop where
  ret : z.mem.load .b8 Y.ret = some out.r0
  units : z.mem.load .b8 Y.units = some out.units
  paid : out.units.toNat < 2 ^ 63
  data : z.returnData = out.returnData ∧ z.returnProgramId = out.returnProgramId
  mem : MemRel (InStale ((Y.jnl.toNat, Y.jEnd) :: Y.own)) z.mem out.mem

/-- **The graph**: how a run of accepted code went through it. -/
theorem code_run (hg : Q.cfg.enableStackFrameGaps = false) (hC : Obeys sys C) (hY : Y.wf L = true) (hA : ∀ (j : Nat) (r : QSt), A[j]? = some r → r.wf L = true) {G : Graph}
    (hG : ∀ (j : Nat) (r : QSt), A[j]? = some r → QTracks Q L C Y A false r (G.nodes.getD j .miss)) {c : ExitCode} {z : VmState} :
    ∀ (N j : Nat) (r : QSt) (ρ : Vals) (m : GuestMem) (q : VmState), A[j]? = some r → QRel L Y m₀ r ρ m q → runFuel Q (metered (veiled sys C Y) Y.units) N q = .halt c z →
      Undoable L Y m₀ z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ n out, grun Q.version sys G (N + 1) n j ρ m q.returnData q.returnProgramId = some out ∧ Left L Y out z) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro j r ρ m q hj hr hrun
    cases qtracks_sound hg hC hY hA (hG j r hj) ρ m q N hr hrun with
    | ends h1 h2 =>
      refine ⟨h1, fun a b => ?_⟩
      obtain ⟨v, u, m', k1, k2, k3, k4, k5, k6⟩ := h2 a b
      refine ⟨1, ⟨v, u, m', q.returnData, q.returnProgramId⟩, ?_, ⟨k3, k4, k2, k5, k6⟩⟩
      simp only [grun, gseg, k1]
    | jump k1 k2 k3 k4 k5 k6 =>
      rename_i j' ρ' m' r' q' n
      simp only [Bool.false_eq_true, ↓reduceIte] at k5
      obtain ⟨h1, h2⟩ := ih n (by omega) j' r' ρ' m' q' k2 k3 k6
      refine ⟨h1, fun a b => ?_⟩
      obtain ⟨n', out, g1, g2⟩ := h2 a b
      refine ⟨n', out, ?_, g2⟩
      cases n' with
      | zero => simp [grun] at g1
      | succ n' =>
        have g1' := grun_mono (f' := N + 1) (by omega) g1
        unfold grun at g1 g1' ⊢
        rw [k4.1, k4.2] at g1'
        cases hs : gseg Q.version G (n + 1) j' ρ' m' with
        | none => rw [hs] at g1; cases g1
        | some res =>
          have e1 : gseg Q.version G (N + 1) j' ρ' m' = some res := gseg_mono hs (by omega)
          have e2 : gseg Q.version G (N + 1) j ρ m = some res := by
            rw [gseg, k1]; exact gseg_mono hs (by omega)
          rw [e1] at g1'; rw [e2]; exact g1'
    | call k1 k2 k3 k4 k5 k6 k7 k8 k9 =>
      rename_i h rs u j' args ρ' m' g r' q' n
      obtain ⟨h1, h2⟩ := ih n k8 j' r' _ _ q' k4 k5 k9
      refine ⟨h1, fun a b => ?_⟩
      obtain ⟨n', out, g1, g2⟩ := h2 a b
      refine ⟨n' + 1, out, ?_, g2⟩
      rw [k6, k7] at g1
      have g1 := grun_mono (f' := N + 1) (by omega) g1
      unfold grun
      rw [gseg, k1]
      dsimp only
      rw [ite_eq_left k2, k3]
      exact g1

/-! ## The program -/

/-- How the host starts the code: on the program's memory, with the program's `r2` and units in registers. -/
structure CodeStarts (Q : VerifiedProgram) (Y : Lay) (p q : VmState) : Prop where
  pc : q.pc = Q.entryPc
  size : q.regs.size = 11
  regs : q.regs[1]! = 0x400000000 ∧ q.regs[2]! = p.regs[2]! ∧ q.regs[3]! = p.cu.toUInt64 ∧ q.regs[10]! = Y.fp
  frames : q.frames = #[]
  mem : q.mem = p.mem
  data : q.returnData = p.returnData ∧ q.returnProgramId = p.returnProgramId

/-- How the host starts the code where a graph begins (`BeginsAt`). In the middle of a run it gets the program's registers, and the units in one that the graph has no use for (`Midway.spare`); the host has
looked that the code's own words are zero there, which they are where no run of the program comes. When `Y.fregs ≠ 0` (`call_depth >= 1` with dynamic saved caller `r6..r9`), the host writes those saved
registers into `[Y.fregs, Y.fregs + 32 * depth)` inside `Y.own`, leaving every other byte equal to `p.mem`. -/
structure CodeBegins (Q : VerifiedProgram) (L : Lims) (Y : Lay) (p q : VmState) : Prop where
  pc : q.pc = Q.entryPc
  size : q.regs.size = 11
  regs : match L.entry with
    | none => q.regs[1]! = 0x400000000 ∧ q.regs[2]! = p.regs[2]! ∧ q.regs[3]! = p.cu.toUInt64
    | some E => ∀ r, r < 10 → q.regs[r]! = if r = E.spare then p.cu.toUInt64 else p.regs[r]!
  fp : q.regs[10]! = Y.fp
  frames : q.frames = #[]
  mem : MemRel (InStale (codeStale L Y)) q.mem p.mem
  fregs : ∀ c ∈ codeCells L Y, match c with
    | ⟨.k a, .b8, .v i 0⟩ => q.mem.load .b8 a = some ((startVals L p).getD i 0)
    | _ => True
  data : q.returnData = p.returnData ∧ q.returnProgramId = p.returnProgramId
  zero : ∀ a, InStale ((Y.jnl.toNat, Y.jEnd) :: Y.own) a → ZeroAt p.mem a

/-- The code's own words are on its stack or heap. -/
theorem Lay.own_addr (hY : Y.wf L = true) {a : Nat} (h : InStale ((Y.jnl.toNat, Y.jEnd) :: Y.own) a) : OwnAddr L a := by
  unfold Lay.wf at hY
  simp only [Bool.and_eq_true] at hY
  obtain ⟨r, hr, h1, h2⟩ := h
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Lims.own_addr hY.1.1.2 h1 (by unfold Lay.jEnd at h2; exact h2)
  · have := (List.all_eq_true.mp hY.1.1.1.1) r hr
    rw [decide_eq_true_eq] at this
    exact .inl ⟨by omega, by omega⟩

theorem CodeStarts.begins {P : VerifiedProgram} {p q : VmState} (hY : Y.wf L = true) (hp : Starts P L p) (h : CodeStarts Q Y p q) : CodeBegins Q L Y p q where
  pc := h.pc
  size := h.size
  regs := by rw [hp.whole]; exact ⟨h.regs.1, h.regs.2.1, h.regs.2.2.1⟩
  fp := h.regs.2.2.2
  frames := h.frames
  mem := by rw [h.mem]; exact .refl _ _
  fregs c hc := by unfold codeCells at hc; rw [hp.whole] at hc; cases hc
  data := h.data
  zero a ha := hp.zero a (Lay.own_addr hY ha)

private theorem codeStale_spec (hY : Y.wf L = true) {a : Nat} (h : InStale (codeStale L Y) a) :
    (Y.jEnd ≤ a) ∧ (0x200000000 ≤ a ∧ a < 0x200000000 + L.stack) ∧ InStale Y.own a := by
  unfold Lay.wf at hY
  simp only [Bool.and_eq_true] at hY
  have hf := hY.2
  unfold codeStale at h
  cases he : L.entry with
  | none => rw [he] at h; obtain ⟨_, hs, _⟩ := h; cases hs
  | some E =>
    rw [he] at h hf
    dsimp only at h hf
    by_cases hne : (Y.fregs != 0 && !E.frames.isEmpty && L.own Y.fregs.toNat (32 * E.frames.length)) = true
    · rw [ite_eq_left hne] at h
      obtain ⟨s, hs, h1, h2⟩ := h
      simp only [List.mem_singleton] at hs; subst hs
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
      simp only [Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hf
      rcases hf with (h0 | hemp) | ⟨⟨hj, hlo, hhi⟩, r, hr, hr1, hr2⟩
      · exact absurd h0 hne.1.1
      · exact absurd hemp hne.1.2
      · exact ⟨by omega, ⟨by omega, by omega⟩, r, hr, by omega, by omega⟩
    · rw [ite_eq_right hne] at h; obtain ⟨_, hs, _⟩ := h; cases hs

private theorem codeCells_ok : ∀ {E : Midway} {base : UInt64} {c : Cell},
    c ∈ E.frameCells base → ∃ a i, c = ⟨.k a, .b8, .v i 0⟩ ∧ i < E.n := by
  intro E base
  have go : ∀ (mfs : List MidwayFrame) (k : Nat) (c : Cell),
      c ∈ Midway.frameCells.go base k mfs → ∃ a i, c = ⟨.k a, .b8, .v i 0⟩ ∧ i < 12 + 4 * (k + mfs.length) := by
    intro mfs
    induction mfs with
    | nil => intro _ _ hc; cases hc
    | cons mf rest ih =>
      intro k c hc
      simp only [Midway.frameCells.go, List.mem_append, List.mem_filterMap, List.mem_range] at hc
      rcases hc with ⟨j, hj, hfc⟩ | hrest
      · split at hfc
        · simp only [Option.some.injEq] at hfc; subst hfc
          exact ⟨_, 12 + 4 * k + j, rfl, by simp only [List.length_cons]; omega⟩
        · cases hfc
      · obtain ⟨a, i, rfl, hlt⟩ := ih (k + 1) c hrest
        exact ⟨a, i, rfl, by simp only [List.length_cons]; omega⟩
  intro c hc
  obtain ⟨a, i, rfl, hlt⟩ := go E.frames 0 c hc
  exact ⟨a, i, rfl, by simpa [Midway.n] using hlt⟩

private theorem memRel_stack_ro {S : Nat → Prop} {p q : GuestMem} (hW : World L p) (hm : MemRel S q p)
    (hS : ∀ a, S a → 0x200000000 ≤ a ∧ a < 0x200000000 + L.stack) :
    ∀ ix, (regionAt p ix).writable = false → (regionAt q ix).data = (regionAt p ix).data := by
  intro ix hro
  have hne : ix ≠ .flat .stack := fun he => by
    subst he; simp only [regionAt, getRegion] at hro; rw [hW.stack.2.2] at hro; cases hro
  have e := hm.lay.reg ix
  cases hd1 : (regionAt q ix).data with | mk dq =>
  cases hd2 : (regionAt p ix).data with | mk dp =>
  congr 1
  apply Array.ext
  · have := e.2.1; rw [hd1, hd2] at this; exact this
  · intro i h1 h2
    have hi : i < (regionAt q ix).data.size := by rw [hd1]; exact h1
    have hb := hm.byte ix i hi fun hs => by
      obtain ⟨hlo, hhi⟩ := hS _ hs
      have hs0 : (regionAt p (.flat .stack)).vaddr.toNat = 0x200000000 := by
        show p.stack.vaddr.toNat = 0x200000000; rw [hW.stack.1]; rfl
      have hst : (regionAt p (.flat .stack)).data.size ≥ L.stack := hW.stack.2.1
      have hi2 : i < (regionAt p ix).data.size := by rw [← e.2.1]; exact hi
      refine hW.apart ix (.flat .stack) i ((regionAt q ix).vaddr.toNat + i - 0x200000000) hne hi2
        (by omega) ?_
      rw [← e.1, hs0]; omega
    rw [hd1, hd2] at hb
    have g1 : ByteArray.get! ⟨dq⟩ i = dq[i] := getElem!_pos dq i h1
    have g2 : ByteArray.get! ⟨dp⟩ i = dp[i] := getElem!_pos dp i h2
    rw [← g1, ← g2]; exact hb

private theorem inStale_cutRange {l h : Nat} {rs : List (Nat × Nat)} {a : Nat}
    (hr : InStale (cutRange l h rs) a) : InStale rs a ∧ (a < l ∨ h ≤ a) := by
  obtain ⟨s, hs, h1, h2⟩ := hr
  simp only [cutRange, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq] at hs
  obtain ⟨r, hr', rfl | rfl, _⟩ := hs <;> exact ⟨⟨r, hr', by omega, by omega⟩, by omega⟩

theorem code_begins {P : VerifiedProgram} {p q : VmState} (hY : Y.wf L = true) (hp : BeginsAt P L p) (h : CodeBegins Q L Y p q) :
    QRel L Y p.mem (codeStart Q L Y) (startVals L p) p.mem q := by
  have hjnl0 : Jnl L Y p.mem [] p.mem :=
    Jnl.empty hY hp.world fun a h1 h2 => h.zero a ⟨_, List.mem_cons_self .., h1, h2⟩
  have hjnlq : Jnl L Y p.mem [] q.mem :=
    hjnl0.change hY h.mem (fun a ha => by
      obtain ⟨hge, hst, _⟩ := codeStale_spec hY ha
      exact ⟨Or.inr hge, Or.inl (.inl hst)⟩)
      (memRel_stack_ro hp.world h.mem fun a ha => (codeStale_spec hY ha).2.1)
  refine ⟨?_, rfl, .inr ⟨[], hjnlq, by simp [codeStart, Vl.ev], fun b hb => (nomatch hb)⟩,
    fun _ a ⟨r, hr, k⟩ => h.zero a ⟨r, List.mem_cons_of_mem _ hr, k⟩⟩
  have fp : Is (startVals L p) (some (.k Y.fp)) q.regs[10]! := by rw [h.fp]; exact .const _ _
  have hsz := startVals_size hp
  refine
    { pc := h.pc
      vars := hsz
      psz := h.size
      ssz := by simp only [codeStart, codeRegs]; split <;> rfl
      regs := ?_
      frames := by rw [h.frames]; exact .nil
      units := fun _ h => nomatch h
      cells := fun c hc => ?_
      mem := h.mem
      bnds := fun b hb => (nomatch hb)
      world := hp.world.same h.mem.lay
      own := fun a ha => Or.inl (codeStale_spec hY ha).2.1
      zero := ?_ }
  · have hr := h.regs
    simp only [codeStart, codeRegs]
    cases he : L.entry with
    | none =>
      rw [he] at hr
      obtain ⟨r1, r2, r3⟩ := hr
      have hs : startVals L p = #[p.regs[2]!, p.cu.toUInt64] := by unfold startVals; rw [he]
      rw [hs] at fp ⊢
      intro r hr
      match r, hr with
      | 0, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact fun _ h => nomatch h
      | 1, _ => rw [r1]; exact .const _ _
      | 2, _ => intro v hv; cases hv; exact ⟨rfl, by rw [r2]; simp [Vl.ev]⟩
      | 3, _ => intro v hv; cases hv; exact ⟨rfl, by rw [r3]; simp [Vl.ev]⟩
      | 10, _ => exact fp
      | n + 11, h => omega
    | some E =>
      rw [he] at hr
      have K := begins_rel hp
      have key : ∀ r, r < 10 → Is (startVals L p) (E.code r) q.regs[r]! := by
        intro r h10
        rw [hr r h10]
        unfold Midway.code
        by_cases hsp : r = E.spare
        · rw [ite_eq_left hsp, ite_eq_left hsp]
          have := K.units
          rw [(start_mid he).1] at this
          exact this
        · rw [ite_eq_right hsp, ite_eq_right hsp]
          have := K.regs r (by omega)
          rw [(start_mid he).2 r (by omega)] at this
          exact this
      intro r hr
      match r, hr with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact key _ (by omega)
      | 10, _ => exact fp
      | n + 11, h => omega
  · simp only [codeStart] at hc
    have hf := h.fregs c hc
    unfold codeCells at hc
    cases he : L.entry with
    | none => rw [he] at hc; cases hc
    | some E =>
      rw [he] at hc
      dsimp only at hc
      split at hc
      · split at hc
        · obtain ⟨a, i, rfl, hlt⟩ := codeCells_ok hc
          have hlt' : i < (startVals L p).size := by rw [hsz]; unfold startSize; rw [he]; exact hlt
          exact ⟨rfl, by simp only [Vl.ok, decide_eq_true_eq]; exact hlt', by simp only [Vl.ev, UInt64.add_zero]; exact hf⟩
        · cases hc
      · cases hc
  · intro a ha
    simp only [codeStart, codeZero] at ha
    cases he : L.entry with
    | none =>
      have hz : ∀ a, OwnAddr L a → ZeroAt p.mem a := by unfold BeginsAt at hp; rw [he] at hp; exact Starts.zero hp
      rw [he] at ha
      obtain ⟨s, hs, h1, h2⟩ := ha
      have hst : ¬ InStale (codeStale L Y) a := by unfold codeStale; rw [he]; rintro ⟨_, hx, _⟩; cases hx
      have hzq : ∀ oa, ZeroAt p.mem a → FirstAt L q.mem a := fun oa hzp =>
        FirstAt.of_zero oa fun ix i hi hv => by
          rw [h.mem.byte ix i hi (by rw [hv]; exact hst)]
          exact hzp ix i (by rw [← (h.mem.lay.reg ix).2.1]; exact hi) (by rw [← (h.mem.lay.reg ix).1]; exact hv)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hzq (.inl ⟨h1, h2⟩) (hz a (.inl ⟨h1, h2⟩))
      · exact hzq (.inr ⟨h1, h2⟩) (hz a (.inr ⟨h1, h2⟩))
    | some E =>
      rw [he] at ha
      dsimp only at ha
      by_cases hne : (Y.fregs != 0 && !E.frames.isEmpty) = true
      · rw [ite_eq_left hne] at ha
        obtain ⟨hown, hout⟩ := inStale_cutRange ha
        have hst : ¬ InStale (codeStale L Y) a := by
          unfold codeStale; rw [he]; dsimp only
          by_cases hown2 : (Y.fregs != 0 && !E.frames.isEmpty && L.own Y.fregs.toNat (32 * E.frames.length)) = true
          · rw [ite_eq_left hown2]
            rintro ⟨s, hs, g1, g2⟩; simp only [List.mem_singleton] at hs; subst hs; omega
          · rw [ite_eq_right hown2]; rintro ⟨_, hs, _⟩; cases hs
        refine FirstAt.of_zero (Lay.own_addr hY hown) fun ix i hi hv => ?_
        rw [h.mem.byte ix i hi (by rw [hv]; exact hst)]
        exact h.zero a hown ix i (by rw [← (h.mem.lay.reg ix).2.1]; exact hi) (by rw [← (h.mem.lay.reg ix).1]; exact hv)
      · rw [ite_eq_right hne] at ha
        have hst : ¬ InStale (codeStale L Y) a := by
          unfold codeStale; rw [he]; dsimp only
          have hne' : ¬ (Y.fregs != 0 && !E.frames.isEmpty && L.own Y.fregs.toNat (32 * E.frames.length)) = true := by
            intro h1; simp only [Bool.and_eq_true] at h1; exact hne (by simp [h1.1])
          rw [ite_eq_right hne']; rintro ⟨_, hs, _⟩; cases hs
        refine FirstAt.of_zero (Lay.own_addr hY ha) fun ix i hi hv => ?_
        rw [h.mem.byte ix i hi (by rw [hv]; exact hst)]
        exact h.zero a ha ix i (by rw [← (h.mem.lay.reg ix).2.1]; exact hi) (by rw [← (h.mem.lay.reg ix).1]; exact hv)

/-- What the program's end and the code's end have in common. -/
structure SameEnd (Y : Lay) (y z : VmState) : Prop where
  ret : z.mem.load .b8 Y.ret = some (y.getReg 0)
  units : z.mem.load .b8 Y.units = some y.cu.toUInt64
  data : z.returnData = y.returnData ∧ z.returnProgramId = y.returnProgramId
  accounts : SameAccounts y.mem z.mem

/-- **A graph's answers are the program's.** Runs start where the graph begins (`BeginsAt`), with some units; `F` bounds what a node costs. -/
def Answers (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (G : Graph) (F : Nat) : Prop :=
  ∀ {p : VmState}, BeginsAt P L p → ∀ {f n : Nat}, f * F < 2 ^ 62 → 0 ≤ p.cu.toInt → ∀ {out : Outcome},
    grun P.version sys G f n 0 (startVals L p) p.mem p.returnData p.returnProgramId = some out → out.units.toNat < 2 ^ 63 →
    ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧
      z.returnProgramId = out.returnProgramId ∧ SameAccounts z.mem out.mem

theorem Follows.answers {P : VerifiedProgram} (hS : Obeys sys C) {G : Graph} {A : Array KSt} {F : Nat} (h : Follows P L C G A F) (hcut : L.cut = none := by rfl) : Answers P sys L G F :=
  fun hp _ _ hf hcu _ hg ho => h.sound hS hp hf hcu hg ho hcut

/-- A handover-cut graph's answers (`L.cut = some c`): either early exit with 0 at `c.sentinelAddr`,
    or verified handover at `c.pc` with exact state at `c.hoBase` (`HandoverMem`). -/
def AnswersCut (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (c : HandoverCut) (G : Graph) (F : Nat) : Prop :=
  ∀ {p : VmState}, BeginsAt P L p → ∀ {f n : Nat}, f * F < 2 ^ 62 → 0 ≤ p.cu.toInt → ∀ {out : Outcome},
    grun P.version sys G f n 0 (startVals L p) p.mem p.returnData p.returnProgramId = some out → out.units.toNat < 2 ^ 63 →
    (out.mem.load .b8 c.sentinelAddr = some 0 ∧
      ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = out.r0 ∧ z.cu.toUInt64 = out.units ∧ z.returnData = out.returnData ∧
        z.returnProgramId = out.returnProgramId ∧ SameAccounts z.mem out.mem) ∨
    (∃ k q, Steps P sys k p q ∧ q.pc = c.pc ∧ q.cu.toUInt64 = out.units ∧ q.returnData = out.returnData ∧
      q.returnProgramId = out.returnProgramId ∧ World L q.mem ∧ HandoverMem L c q out.mem)

theorem Follows.answersCut {P : VerifiedProgram} (hS : Obeys sys C) {G : Graph} {A : Array KSt} {F : Nat} (h : Follows P L C G A F) {c : HandoverCut} (hcut : L.cut = some c) :
    AnswersCut P sys L c G F :=
  fun hp _ _ hf hcu _ hg ho => h.sound_cut hS hcut hp hf hcu hg ho

/-- `Y.jnl..Y.jEnd` and every range in `Y.own` lie on the stack strictly above `[c.hoBase, c.hoBase + c.bytes)`. -/
def Lay.aboveCut (L : Lims) (Y : Lay) (c : HandoverCut) : Bool :=
  decide (c.hoBase.toNat + c.bytes ≤ Y.jnl.toNat ∧ Y.jEnd ≤ 0x200000000 + L.stack) &&
  Y.own.all fun r => decide (c.hoBase.toNat + c.bytes ≤ r.1)

/-- What synthesized `G_pre` code leaves at handover (`z.mem.load .b8 c.sentinelAddr = some handoverMagic`):
    all 11 registers and all suspended frame `r6..r9` at `c.hoBase`, exact memory agreement outside
    `((Y.jnl, Y.jEnd) :: (c.hoBase, c.hoBase + c.bytes) :: Y.own)`, and `y.mem` is zero across all of those ranges. -/
structure HandoverCodeEnd (L : Lims) (Y : Lay) (c : HandoverCut) (y z : VmState) : Prop where
  units : z.mem.load .b8 Y.units = some y.cu.toUInt64
  data : z.returnData = y.returnData ∧ z.returnProgramId = y.returnProgramId
  psz : y.regs.size = 11
  regs : ∀ r, r < 11 → z.mem.load .b8 (c.hoBase + (8 * r).toUInt64) = some y.regs[r]!
  flen : y.frames.size = c.frames.length
  frames : ∀ k (hk : k < c.frames.length),
    let cf := y.frames.toList.reverse[k]!
    let exp := c.frames[k]
    cf.returnPc = exp.1 ∧ cf.savedR10 = exp.2 ∧
    z.mem.load .b8 (c.hoBase + (8 * (11 + 4 * k)).toUInt64) = some cf.savedR6 ∧
    z.mem.load .b8 (c.hoBase + (8 * (11 + 4 * k + 1)).toUInt64) = some cf.savedR7 ∧
    z.mem.load .b8 (c.hoBase + (8 * (11 + 4 * k + 2)).toUInt64) = some cf.savedR8 ∧
    z.mem.load .b8 (c.hoBase + (8 * (11 + 4 * k + 3)).toUInt64) = some cf.savedR9
  sentinel : z.mem.load .b8 c.sentinelAddr = some handoverMagic
  mem : MemRel (InStale ((Y.jnl.toNat, Y.jEnd) :: (c.hoBase.toNat, c.hoBase.toNat + c.bytes) :: Y.own)) z.mem y.mem
  /-- A host may clear entire dirty lines from the aligned cut upwards,
      including bytes between journal entries and spill words. -/
  zeroAbove : ∀ a, c.hoBase.toNat ≤ a → a < 0x200000000 + L.stack → ZeroAt y.mem a
  zeroScratch : ∀ a, InStale ((Y.jnl.toNat, Y.jEnd) :: (c.hoBase.toNat, c.hoBase.toNat + c.bytes) :: Y.own) a → ZeroAt y.mem a

/-- **Code that follows a graph**, with the notes `A` at its nodes. -/
structure QFollows (Q : VerifiedProgram) (L : Lims) (C : CallSpec) (ver : Version) (Y : Lay) (G : Graph) (A : Array QSt) : Prop where
  version : Q.version = ver
  gaps : Q.cfg.enableStackFrameGaps = false
  lay : Y.wf L = true
  wf : ∀ (j : Nat) (r : QSt), A[j]? = some r → r.wf L = true
  start : ∃ s, A[0]? = some s ∧ qentails Y (codeStart Q L Y) s (startArgs L) = true
  nodes : ∀ (j : Nat) (r : QSt), A[j]? = some r → QTracks Q L C Y A false r (G.nodes.getD j .miss)

/-- **What such code is worth.** The program starts as the runtime starts it, the code on the same memory. However the run of the code ends, the journal
takes the accounts back (`Undoable`); and if it ends with `r0 = 1`, the program ends well, and what it returns, its units, its return data and its accounts
are the code's. -/
theorem QFollows.sound {P : VerifiedProgram} (hS : Obeys sys C) {G : Graph} {F : Nat} (hG : Answers P sys L G F) (hN : QFollows Q L C P.version Y G A) {p q z : VmState}
    (hp : BeginsAt P L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeBegins Q L Y p q) {n : Nat} {c : ExitCode} (hn : (n + 1) * F < 2 ^ 62) (hrun : runFuel Q (metered (veiled sys C Y) Y.units) n q = .halt c z) :
    Undoable L Y p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd Y y z) := by
  obtain ⟨s, hs, h0⟩ := hN.start
  have e := qentails_sound hN.lay (hN.wf 0 s hs) h0 (code_begins (Q := Q) hN.lay hp hq)
  rw [startArgs_ev hp] at e
  obtain ⟨h1, h2⟩ := code_run hN.gaps hS hN.lay hN.wf hN.nodes n 0 s _ _ q hs e hrun
  refine ⟨h1, fun a b => ?_⟩
  obtain ⟨n', out, g1, g2⟩ := h2 a b
  rw [hN.version, hq.data.1, hq.data.2] at g1
  obtain ⟨k, y, y1, y2, y3, y4, y5, y6⟩ := hG hp hn hcu g1 g2.paid
  refine ⟨k, y, y1, by rw [g2.ret, y2], by rw [g2.units, y3], ⟨g2.data.1.trans y4.symm, g2.data.2.trans y5.symm⟩, ?_⟩
  have hW : World L z.mem := h1.1
  obtain ⟨w1, w2⟩ := accounts_same hW (g2.mem.mono fun _ => Lay.own_addr hN.lay)
  refine ⟨y6.1.trans w1.symm, fun ix a1 a2 i hi => ?_⟩
  rw [y6.2 ix a1 a2 i hi]
  exact (w2 ix a1 a2 i (by rw [(w1.reg ix).2.1, ← (y6.1.reg ix).2.1]; exact hi)).symm

/-- **What synthesized `G_pre` code is worth (`L.cut = some cut`, `Y.aboveCut cut = true`)**:
    however the run ends, accounts are undoable; if it ends with `r0 = 1`, then either
    `z.mem.load .b8 cut.sentinelAddr = some 0` (early exit matching `P`) or
    `z.mem.load .b8 cut.sentinelAddr = some handoverMagic` (verified handover at `cut.pc` with exact state). -/
theorem QFollows.sound_cut {P : VerifiedProgram} (hS : Obeys sys C) {cut : HandoverCut} (hstk : cut.stackOk L = true) (hab : Y.aboveCut L cut = true)
    {G : Graph} {F : Nat} (hG : AnswersCut P sys L cut G F) (hN : QFollows Q L C P.version Y G A) {p q z : VmState}
    (hp : BeginsAt P L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeBegins Q L Y p q) {n : Nat} {c : ExitCode} (hn : (n + 1) * F < 2 ^ 62) (hrun : runFuel Q (metered (veiled sys C Y) Y.units) n q = .halt c z) :
    Undoable L Y p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 →
      (z.mem.load .b8 cut.sentinelAddr = some 0 ∧ ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd Y y z) ∨
      (∃ k y, Steps P sys k p y ∧ y.pc = cut.pc ∧ HandoverCodeEnd L Y cut y z)) := by
  obtain ⟨s, hs, h0⟩ := hN.start
  have e := qentails_sound hN.lay (hN.wf 0 s hs) h0 (code_begins (Q := Q) hN.lay hp hq)
  rw [startArgs_ev hp] at e
  obtain ⟨h1, h2⟩ := code_run hN.gaps hS hN.lay hN.wf hN.nodes n 0 s _ _ q hs e hrun
  refine ⟨h1, fun a b => ?_⟩
  obtain ⟨n', out, g1, g2⟩ := h2 a b
  rw [hN.version, hq.data.1, hq.data.2] at g1
  unfold HandoverCut.stackOk at hstk; simp only [decide_eq_true_eq] at hstk
  unfold Lay.aboveCut at hab; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hab
  have hdisj : ∀ (addr : UInt64), cut.hoBase.toNat ≤ addr.toNat → addr.toNat + 8 ≤ cut.hoBase.toNat + cut.bytes →
      z.mem.load .b8 addr = out.mem.load .b8 addr := by
    intro addr ha1 ha2
    refine g2.mem.load .b8 addr fun j hj ⟨o, ho, ho1, ho2⟩ => ?_
    change j < 8 at hj
    rcases List.mem_cons.mp ho with rfl | ho
    · have := hab.1.1; omega
    · have := hab.2 o ho; omega
  have hsent_nat : cut.sentinelAddr.toNat = cut.hoBase.toNat + 8 * (11 + 4 * cut.frames.length) := by
    unfold HandoverCut.sentinelAddr HandoverCut.bytes HandoverCut.words at *
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by show 8 * (11 + 4 * cut.frames.length) < 2 ^ 64; omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hsent_eq : z.mem.load .b8 cut.sentinelAddr = out.mem.load .b8 cut.sentinelAddr :=
    hdisj cut.sentinelAddr (by omega) (by unfold HandoverCut.bytes HandoverCut.words at *; omega)
  have hslot_eq : ∀ i, i < 11 + 4 * cut.frames.length →
      z.mem.load .b8 (cut.hoBase + (8 * i).toUInt64) = out.mem.load .b8 (cut.hoBase + (8 * i).toUInt64) := by
    intro i hi
    have hadd : (cut.hoBase + (8 * i).toUInt64).toNat = cut.hoBase.toNat + 8 * i := by
      unfold HandoverCut.bytes HandoverCut.words at *
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by show 8 * i < 2 ^ 64; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    exact hdisj _ (by omega) (by unfold HandoverCut.bytes HandoverCut.words at *; omega)
  rcases hG hp hn hcu g1 g2.paid with ⟨hsen, k, y, y1, y2, y3, y4, y5, y6⟩ | ⟨k, y, y1, y2, y3, y4, y5, y6, hhm⟩
  · refine .inl ⟨hsent_eq.trans hsen, k, y, y1, by rw [g2.ret, y2], by rw [g2.units, y3], ⟨g2.data.1.trans y4.symm, g2.data.2.trans y5.symm⟩, ?_⟩
    have hW : World L z.mem := h1.1
    obtain ⟨w1, w2⟩ := accounts_same hW (g2.mem.mono fun _ => Lay.own_addr hN.lay)
    refine ⟨y6.1.trans w1.symm, fun ix a1 a2 i hi => ?_⟩
    rw [y6.2 ix a1 a2 i hi]
    exact (w2 ix a1 a2 i (by rw [(w1.reg ix).2.1, ← (y6.1.reg ix).2.1]; exact hi)).symm
  · refine .inr ⟨k, y, y1, y2, ?_⟩
    have hlay := hN.lay
    unfold Lay.wf at hlay
    simp only [Bool.and_eq_true] at hlay
    refine
      { units := by rw [g2.units, y3]
        data := ⟨g2.data.1.trans y4.symm, g2.data.2.trans y5.symm⟩
        psz := hhm.psz
        regs := fun r hr => (hslot_eq r (by omega)).trans (hhm.regs r hr)
        flen := hhm.flen
        frames := fun fk hfk => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hhm.frames fk hfk
          exact ⟨f1, f2, (hslot_eq _ (by omega)).trans f3, (hslot_eq _ (by omega)).trans f4,
            (hslot_eq _ (by omega)).trans f5, (hslot_eq _ (by omega)).trans f6⟩
        sentinel := hsent_eq.trans hhm.sentinel
        mem := (g2.mem.mono fun a ⟨o, ho, ho1, ho2⟩ => by
            rcases List.mem_cons.mp ho with rfl | ho
            · exact ⟨_, List.mem_cons_self .., ho1, ho2⟩
            · exact ⟨o, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho), ho1, ho2⟩).trans
          (hhm.mem.mono fun a ⟨o, ho, ho1, ho2⟩ => by
            simp only [List.mem_singleton] at ho; subst ho
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ho1, ho2⟩)
        zeroAbove := hhm.zeroAbove
        zeroScratch := fun a ⟨o, ho, ho1, ho2⟩ => by
          rcases List.mem_cons.mp ho with rfl | ho
          · exact hhm.zeroAbove a (by have := hab.1.1; omega) (by have := hab.1.2; omega)
          · rcases List.mem_cons.mp ho with rfl | ho
            · exact hhm.zeroAbove a ho1 (by omega)
            · have hown := List.all_eq_true.mp hlay.1.1.1.1 o ho
              rw [decide_eq_true_eq] at hown
              have := hab.2 o ho
              exact hhm.zeroAbove a (by omega) (by omega) }

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.QFollows.sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.QFollows.sound_cut
