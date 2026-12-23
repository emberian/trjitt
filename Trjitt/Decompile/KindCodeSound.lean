-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCodeCall

/-!
# What the code of a graph is worth

`code_sound`: code that `codeOk` accepts for a graph that `certifyKind` accepts for a program. If a run of the code ends with `r0 = 1`, the program
ends well from the same start, with the value and the units that the code left in their words, and the code has left the accounts as the program
does. However a run ends, the journal takes the accounts back to the start (`Undoable`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {Q : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {Y : Lay} {m₀ : GuestMem} {C : CallSpec} {A : Array QSt}

/-! ## Along a tree -/

/-- How a run of the code that ended as `c`, `z` went through the tree `t`: it ended there, or got to a node, or through a call to a node. -/
inductive Walk (Q : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (Y : Lay) (m₀ : GuestMem) (A : Array QSt) (t : GTree) (ρ : Vals) (m : GuestMem) (q : VmState) (N : Nat) (c : ExitCode)
    (z : VmState) (moved : Bool) : Prop
  | ends : Undoable L Y m₀ z.mem → (c = .ok → z.getReg 0 = 1 → ∃ r u m', gtree Q.version t ρ m = some (.done r u m') ∧ u.toNat < 2 ^ 63 ∧ z.mem.load .b8 Y.ret = some r ∧
      z.mem.load .b8 Y.units = some u ∧ SameData q z ∧ MemRel (OwnAddr L) z.mem m') → Walk Q sys L Y m₀ A t ρ m q N c z moved
  | jump {j ρ' m' r q' n} : gtree Q.version t ρ m = some (.jump j ρ' m') → A[j]? = some r → QRel L Y m₀ r ρ' m' q' → SameData q q' → n + (if moved then 0 else 1) ≤ N →
      runFuel Q (metered sys Y.units) n q' = .halt c z → Walk Q sys L Y m₀ A t ρ m q N c z moved
  | call {h rs u j args ρ' m' g r q' n} : gtree Q.version t ρ m = some (.call h rs u j args ρ' m') → u.toNat < 2 ^ 63 → sys h (seen rs u m' q.returnData q.returnProgramId) = .cont g →
      A[j]? = some r → QRel L Y m₀ r (args.map (·.ev ((ρ'.push g.regs[0]!).push g.cu.toUInt64))) g.mem q' → q'.returnData = g.returnData → q'.returnProgramId = g.returnProgramId → n < N →
      runFuel Q (metered sys Y.units) n q' = .halt c z → Walk Q sys L Y m₀ A t ρ m q N c z moved

/-- Steps in front. -/
theorem Walk.back {t t' : GTree} {ρ ρ' : Vals} {m m' : GuestMem} {q q' : VmState} {N n : Nat} {c : ExitCode} {z : VmState} {moved : Bool} (h : Walk Q sys L Y m₀ A t' ρ' m' q' n c z true)
    (ht : gtree Q.version t ρ m = gtree Q.version t' ρ' m') (hd : SameData q q') (hn : n < N) : Walk Q sys L Y m₀ A t ρ m q N c z moved := by
  have tr : ∀ {z}, SameData q' z → SameData q z := fun h => ⟨h.1.trans hd.1, h.2.trans hd.2⟩
  cases h with
  | ends h1 h2 =>
    refine .ends h1 fun a b => ?_
    obtain ⟨r, u, m1, k1, k2, k3, k4, k5, k6⟩ := h2 a b
    exact ⟨r, u, m1, ht.trans k1, k2, k3, k4, tr k5, k6⟩
  | jump k1 k2 k3 k4 k5 k6 => exact .jump (ht.trans k1) k2 k3 (tr k4) (by split <;> simp at k5 <;> omega) k6
  | call k1 k2 k3 k4 k5 k6 k7 k8 k9 => exact .call (ht.trans k1) k2 (by rw [← hd.1, ← hd.2]; exact k3) k4 k5 k6 k7 (by omega) k9

theorem Walk.lost {t : GTree} {ρ : Vals} {m : GuestMem} {q : VmState} {N : Nat} {c : ExitCode} {z : VmState} {moved : Bool} (h : Undoable L Y m₀ z.mem) (hn : ¬ (c = .ok ∧ z.getReg 0 = 1)) :
    Walk Q sys L Y m₀ A t ρ m q N c z moved := .ends h fun a b => (hn ⟨a, b⟩).elim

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
    (hrun : runFuel Q (metered sys Y.units) N q = .halt c z) : Walk Q sys L Y m₀ A t ρ m q N c z moved := by
  have K := hr.rel
  unfold qdone at h
  split at h
  · rename_i r u
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    rcases run_step hrun with ⟨k1, k2⟩ | ⟨n, rfl, hc, k⟩
    · exact .lost (by rw [k2]; exact hr.undo) fun e => k1 e.1
    have hf := no_frames K h3
    have e1 : stepInsn Q (metered sys Y.units) q = .halt .ok { q with cu := q.cu - 1 } := by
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
      exact .ends hr.undo fun _ _ => ⟨_, _, m, rfl, by omega, (find_sound K.cells h5).2, (find_sound K.cells h6).2, ⟨rfl, rfl⟩, K.mem.mono K.own⟩
    · cases h7
  · cases h

/-- **A tree**: how a run of accepted code went through it. -/
theorem qchk_sound (hg : Q.cfg.enableStackFrameGaps = false) (hC : Obeys sys C) (hY : Y.wf L = true) (hA : ∀ (j : Nat) (r : QSt), A[j]? = some r → r.wf L = true) {c : ExitCode} {z : VmState} :
    ∀ (n : Nat) (moved : Bool) (s : QSt) (t : GTree) (ρ : Vals) (m : GuestMem) (q : VmState) (N : Nat), qchk Q L C Y A n moved s t = true → QRel L Y m₀ s ρ m q →
      runFuel Q (metered sys Y.units) N q = .halt c z → Walk Q sys L Y m₀ A t ρ m q N c z moved
  | 0, _, _, _, _, _, _, _, h, _, _ => by simp [qchk] at h
  | n + 1, moved, s, t, ρ, m, q, N, h, hr, hrun => by
    have K := hr.rel
    unfold qchk at h
    dsimp only at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · -- the code gives up
      rw [Bool.and_eq_true] at h
      obtain ⟨k1, k2⟩ := miss_run (by rw [K.pc]; exact h.1) (no_frames K h.2) K.psz hrun
      exact .lost (by rw [k1]; exact hr.undo) k2
    · rw [Bool.and_eq_true] at h
      obtain ⟨hm, h⟩ := h
      split at h
      · rename_i j args
        split at h
        · rename_i r hr'
          exact .jump rfl hr' (qentails_sound hY (hA j r hr') h hr) ⟨rfl, rfl⟩ (by simp [hm]) hrun
        · cases h
      · cases h
    · exact qdone_sound h hr hrun
    split at h
    · -- a system call, and the way behind it
      rename_i s' t' hk
      unfold qcall at hk
      split at hk
      · rename_i x regs u j args
        split at hk
        · rename_i hat
          cases hk
          rcases run_step hrun with ⟨k1, k2⟩ | ⟨N', rfl, hc, k⟩
          · exact .lost (by rw [k2]; exact hr.undo) fun e => k1 e.1
          rcases qcall_sound hC hY hat hr hc with ⟨c', z', h1, h2, h3⟩ | ⟨q', g, h1, h2, h3, h5, h6, h7⟩
          · rw [h1] at k
            rcases k with k | ⟨_, k, _⟩ <;> cases k
            exact .lost h3 fun e => h2 e.1
          · rw [h1] at k
            rcases k with k | ⟨_, k, hrun⟩ <;> cases k
            cases qchk_sound hg hC hY hA n true _ _ _ g.mem q' N' h h7 hrun with
            | ends w1 w2 => exact .lost w1 fun e => by obtain ⟨_, _, _, w, _⟩ := w2 e.1 e.2; simp [gtree] at w
            | jump w1 w2 w3 w4 w5 w6 =>
              simp only [gtree, Option.some.injEq, Res.jump.injEq] at w1
              obtain ⟨rfl, rfl, rfl⟩ := w1
              exact .call rfl h2 h3 w2 w3 (w4.1.trans h5) (w4.2.trans h6) (by simp at w5; omega) w6
            | call w1 => simp [gtree] at w1
        · cases hk
      · cases hk
    · -- the next node of the tree
      have next : ∀ {s' : QSt} {t' : GTree}, 0 < q.cu → ∀ N', N = N' + 1 → (stepInsn Q (metered sys Y.units) q = .halt c z ∨ ∃ q', stepInsn Q (metered sys Y.units) q = .cont q' ∧
          runFuel Q (metered sys Y.units) N' q' = .halt c z) → Goes Q (metered sys Y.units) L Y m₀ t ρ m q s' t' → qchk Q L C Y A n true s' t' = true → Walk Q sys L Y m₀ A t ρ m q N c z moved := by
        intro s' t' _ N' hN k ⟨q', ρ', m', g1, g2, g3, _, g5⟩ hq
        rw [g1] at k
        rcases k with k | ⟨_, k, hrun⟩ <;> cases k
        exact (qchk_sound hg hC hY hA n true s' t' ρ' m' q' N' hq g5 hrun).back g3 g2 (by omega)
      split at h
      · rename_i s' t' hs
        rcases run_step hrun with ⟨k1, k2⟩ | ⟨N', hN, hc, k⟩
        · exact .lost (by rw [k2]; exact hr.undo) fun e => k1 e.1
        rcases qstep_sound (sys := metered sys Y.units) hg hY hs (qstep_in hs) K.vars hr hc with ⟨c', z', w1, w2, w3⟩ | ⟨q', w1, w2, w3, w4, hsz⟩ | g
        · rw [w1] at k
          rcases k with k | ⟨_, k, _⟩ <;> cases k
          exact .lost (by rw [w3]; exact hr.undo) fun e => w2 e.1
        · rw [w1] at k
          rcases k with k | ⟨_, k, hrun⟩ <;> cases k
          obtain ⟨k1, k2⟩ := miss_run w3 w4 hsz hrun
          exact .lost (by rw [k1, w2]; exact hr.undo) k2
        · exact next hc N' hN k g h
      · rename_i s₁ t₁ s₂ t₂ hs
        rw [Bool.and_eq_true] at h
        rcases run_step hrun with ⟨k1, k2⟩ | ⟨N', hN, hc, k⟩
        · exact .lost (by rw [k2]; exact hr.undo) fun e => k1 e.1
        rcases qstep_sound (sys := metered sys Y.units) hg hY hs (qstep_in hs) K.vars hr hc with g | g
        · exact next hc N' hN k g h.1
        · exact next hc N' hN k g h.2
      · split at h
        · rename_i s' hs
          rcases qlog_sound hg hY hs hr hrun with ⟨k1, k2⟩ | ⟨q', N', hN, hrun, g1, g2, -⟩
          · exact .lost k2 fun e => k1 e.1
          · exact (qchk_sound hg hC hY hA n true s' t ρ m q' N' h g2 hrun).back rfl g1 (by omega)
        · split at h
          · rename_i o t' _ _
            rw [Bool.and_eq_true] at h
            obtain ⟨v, hv⟩ := idle_sound (ρ := ρ) h.1 (K.world.same K.mem.lay.symm) Q.version
            have e : gtree Q.version (.op o t') ρ m = gtree Q.version t' (ρ.push v) m := by simp only [gtree, hv, Option.bind_some]
            have := qchk_sound hg hC hY hA n moved _ t' (ρ.push v) m q N h.2 (hr.keep (.push ρ v) (K.push v) rfl) hrun
            cases this with
            | ends h1 h2 => exact .ends h1 (by rw [e]; exact h2)
            | jump k1 k2 k3 k4 k5 k6 => exact .jump (e.trans k1) k2 k3 k4 k5 k6
            | call k1 k2 k3 k4 k5 k6 k7 k8 k9 => exact .call (e.trans k1) k2 k3 k4 k5 k6 k7 k8 k9
          · cases h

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
  mem : MemRel (OwnAddr L) z.mem out.mem

/-- **The graph**: how a run of accepted code went through it. -/
theorem code_run (hg : Q.cfg.enableStackFrameGaps = false) (hC : Obeys sys C) (hY : Y.wf L = true) (hA : ∀ (j : Nat) (r : QSt), A[j]? = some r → r.wf L = true) {G : Graph} {F : Nat}
    (hG : ∀ (j : Nat) (r : QSt), A[j]? = some r → qchk Q L C Y A F false r (G.nodes.getD j .miss) = true) {c : ExitCode} {z : VmState} :
    ∀ (N j : Nat) (r : QSt) (ρ : Vals) (m : GuestMem) (q : VmState), A[j]? = some r → QRel L Y m₀ r ρ m q → runFuel Q (metered sys Y.units) N q = .halt c z →
      Undoable L Y m₀ z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ n out, grun Q.version sys G (N + 1) n j ρ m q.returnData q.returnProgramId = some out ∧ Left L Y out z) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro j r ρ m q hj hr hrun
    cases qchk_sound hg hC hY hA F false r _ ρ m q N (hG j r hj) hr hrun with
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
structure CodeStarts (Q : VerifiedProgram) (p q : VmState) : Prop where
  pc : q.pc = Q.entryPc
  size : q.regs.size = 11
  regs : q.regs[1]! = 0x400000000 ∧ q.regs[2]! = p.regs[2]! ∧ q.regs[3]! = p.cu.toUInt64 ∧ q.regs[10]! = 0x200001000
  frames : q.frames = #[]
  mem : q.mem = p.mem
  data : q.returnData = p.returnData ∧ q.returnProgramId = p.returnProgramId

theorem code_starts {P : VerifiedProgram} {p q : VmState} (hY : Y.wf L = true) (hp : Starts P L p) (h : CodeStarts Q p q) :
    QRel L Y p.mem (codeStart Q L Y) #[p.regs[2]!, p.cu.toUInt64] p.mem q := by
  obtain ⟨r1, r2, r3, r10⟩ := h.regs
  refine ⟨?_, rfl, [], by rw [h.mem]; exact .empty hY hp.world hp.zero, by simp [codeStart, Vl.ev], fun b hb => (nomatch hb)⟩
  refine
    { pc := h.pc
      vars := rfl
      psz := h.size
      ssz := rfl
      regs := fun r hr => ?_
      frames := by rw [h.frames]; exact .nil
      units := fun _ h => nomatch h
      cells := fun c hc => (nomatch hc)
      mem := by rw [h.mem]; exact .refl _ _
      bnds := fun b hb => (nomatch hb)
      world := by rw [h.mem]; exact hp.world
      own := fun a ⟨s, hs, _⟩ => (nomatch hs)
      zero := fun a ⟨s, hs, h1, h2⟩ => ?_ }
  · match r, hr with
    | 0, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact fun _ h => nomatch h
    | 1, _ => rw [r1]; exact .const _ _
    | 2, _ => intro v hv; cases hv; exact ⟨rfl, by rw [r2]; simp [Vl.ev]⟩
    | 3, _ => intro v hv; cases hv; exact ⟨rfl, by rw [r3]; simp [Vl.ev]⟩
    | 10, _ => rw [r10]; exact .const _ _
    | n + 11, h => omega
  · rw [h.mem]
    refine hp.zero a ?_
    simp only [codeStart, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩

/-- What the program's end and the code's end have in common. -/
structure SameEnd (Y : Lay) (y z : VmState) : Prop where
  ret : z.mem.load .b8 Y.ret = some (y.getReg 0)
  units : z.mem.load .b8 Y.units = some y.cu.toUInt64
  data : z.returnData = y.returnData ∧ z.returnProgramId = y.returnProgramId
  accounts : SameAccounts y.mem z.mem

/-- **What the code of a graph is worth.** `hC`: the graph is accepted for the program `P`; `hN`: the code `Q` is accepted for the graph. The program
starts as the runtime starts it, the code on the same memory. However the run of the code ends, the journal takes the accounts back (`Undoable`);
and if it ends with `r0 = 1`, the program ends well, and what it returns, its units, its return data and its accounts are the code's. -/
theorem code_sound {P : VerifiedProgram} (hS : Obeys sys C) {K : KCert} (hC : certifyKind P L C K = true) {N : Notes} (hN : codeOk Q L C P.version K.graph N = true) {p q z : VmState}
    (hp : Starts P L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts Q p q) {n : Nat} {c : ExitCode} (hn : (n + 1) * K.fuel < 2 ^ 62) (hrun : runFuel Q (metered sys N.lay.units) n q = .halt c z) :
    Undoable L N.lay p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd N.lay y z) := by
  unfold codeOk at hN
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hN
  obtain ⟨⟨⟨⟨⟨hver, hg⟩, hY⟩, hw⟩, h0⟩, hc⟩ := hN
  have hver : Q.version = P.version := by revert hver; cases Q.version <;> cases P.version <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)
  have hA : ∀ (j : Nat) (r : QSt), N.states[j]? = some r → r.wf L = true := by
    intro j r hj
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hj
    exact (Array.all_eq_true.mp hw) j hlt
  have hall : ∀ (j : Nat) (r : QSt), N.states[j]? = some r → qchk Q L C N.lay N.states N.fuel false r (K.graph.nodes.getD j .miss) = true := by
    intro j r hj
    rw [List.all_eq_true] at hc
    have := hc j (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hj).1)
    rw [hj] at this; exact this
  split at h0
  · rename_i s hs
    have e := qentails_sound hY (hA 0 s hs) h0 (code_starts (Q := Q) hY hp hq)
    rw [show (#[Vl.v 0 0, Vl.v 1 0].map (·.ev #[p.regs[2]!, p.cu.toUInt64])) = #[p.regs[2]!, p.cu.toUInt64] by simp [Vl.ev]] at e
    obtain ⟨h1, h2⟩ := code_run hg hS hY hA hall n 0 s _ _ q hs e hrun
    refine ⟨h1, fun a b => ?_⟩
    obtain ⟨n', out, g1, g2⟩ := h2 a b
    rw [hver, hq.data.1, hq.data.2] at g1
    obtain ⟨k, y, y1, y2, y3, y4, y5, y6⟩ := certifyKind_sound hS hC hp hn hcu g1 g2.paid
    refine ⟨k, y, y1, by rw [g2.ret, y2], by rw [g2.units, y3], ⟨g2.data.1.trans y4.symm, g2.data.2.trans y5.symm⟩, ?_⟩
    have hW : World L z.mem := by
      obtain ⟨es, hJ⟩ := h1
      exact hp.world.same hJ.takes.lay
    obtain ⟨w1, w2⟩ := accounts_same hW g2.mem
    refine ⟨y6.1.trans w1.symm, fun ix a1 a2 i hi => ?_⟩
    rw [y6.2 ix a1 a2 i hi]
    exact (w2 ix a1 a2 i (by rw [(w1.reg ix).2.1, ← (y6.1.reg ix).2.1]; exact hi)).symm
  · cases h0

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.code_sound
