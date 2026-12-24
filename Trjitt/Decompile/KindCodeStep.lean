-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindJournal
import Trjitt.Decompile.KindSound

/-!
# One instruction of a graph's code

`QRel`: the code's state is what the notes say (`KRel`, the relation that also ties the program to the graph), and the journal takes the accounts back.
`qstep_sound`, `qlog_sound`: an instruction that the check accepts keeps that, or the machine stops with the memory it had, or the code gives up.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {Q : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {Y : Lay} {m₀ : GuestMem}

/-- **What the notes say of the code's state.** `m₀`: the memory it started on. -/
structure QRel (L : Lims) (Y : Lay) (m₀ : GuestMem) (s : QSt) (ρ : Vals) (m : GuestMem) (q : VmState) : Prop where
  rel : KRel L s.st ρ m q
  top : s.top.ok ρ.size = true
  /-- The journal, if one is kept. -/
  jnl : Y.free = true ∨ ∃ es, Jnl L Y m₀ es q.mem ∧ (s.top.ev ρ).toNat = Y.jnl.toNat + 16 * es.length ∧ ∀ b ∈ s.logged, b.ok ρ.size = true ∧ ∃ e ∈ es, e.1 = b.ev ρ ∧ e.1 ≠ 0
  /-- If none is kept, the graph's memory is zero where the code has its own words. -/
  blank : Y.free = true → ∀ a, InStale Y.own a → ZeroAt m a

/-- The accounts can be taken back: the host has a copy, or the journal is good. -/
def Undoable (L : Lims) (Y : Lay) (m₀ m : GuestMem) : Prop := World L m ∧ (Y.free = true ∨ ∃ es, Jnl L Y m₀ es m)

theorem QRel.undo {s : QSt} {ρ : Vals} {m : GuestMem} {q : VmState} (h : QRel L Y m₀ s ρ m q) : Undoable L Y m₀ q.mem := ⟨h.rel.world, h.jnl.imp_right fun ⟨es, h, _⟩ => ⟨es, h⟩⟩

/-- The code's own state changes, the memory does not. -/
theorem QRel.keep {s : QSt} {ρ ρ' : Vals} {m m' : GuestMem} {q q' : VmState} (h : QRel L Y m₀ s ρ m q) (hg : Grows ρ ρ') {σ' : KSt} (hk : KRel L σ' ρ' m' q') (hm : q'.mem = q.mem)
    (hz : Y.free = true → ∀ a, InStale Y.own a → ZeroAt m' a) : QRel L Y m₀ { s with st := σ' } ρ' m' q' := by
  obtain ⟨t1, t2⟩ := hg _ h.top
  refine ⟨hk, t1, h.jnl.imp_right fun ⟨es, h1, h2, h3⟩ => ?_, hz⟩
  exact ⟨es, by rw [hm]; exact h1, by dsimp only; rw [t2]; exact h2, fun b hb => ⟨(hg _ (h3 b hb).1).1, by rw [(hg _ (h3 b hb).1).2]; exact (h3 b hb).2⟩⟩

/-- Bytes that are not the code's own. -/
theorem off_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a : Vl} {n : Nat} (h : σ.off Y a n = true) : ∀ x, InStale Y.own x → x < (a.ev ρ).toNat ∨ (a.ev ρ).toNat + n ≤ x := by
  intro x ⟨r, hr, h1, h2⟩
  unfold KSt.off at h
  split at h
  · rename_i l u hs
    obtain ⟨g1, g2⟩ := span_sound hb hs
    have := (List.all_eq_true.mp h) r hr
    rw [decide_eq_true_eq] at this
    omega
  · cases h

/-- The graph's step leaves the code's own words zero in its memory. -/
theorem QRel.blank_after {s : QSt} {ρ : Vals} {m m' : GuestMem} {q : VmState} (h : QRel L Y m₀ s ρ m q) {t : GTree} (ha : s.st.apartFrom Y t = true) (hs : Stored t ρ m m') :
    Y.free = true → ∀ a, InStale Y.own a → ZeroAt m' a := by
  intro hf x hx
  rcases hs with rfl | ⟨w, a, v, k, rfl, hs⟩
  · exact h.blank hf x hx
  · simp only [KSt.apartFrom, hf, Bool.not_true, Bool.false_or] at ha
    exact zero_after hs (h.blank hf x hx) (off_sound h.rel.bnds ha x hx)

/-! ## What an instruction does to memory -/

theorem step_mem {i : Insn} {p p' : VmState} (h : stepInsn Q sys p = .cont p') (hi : Q.insns[p.pc]! = some i) (hs : ∀ x, i ≠ .callSyscall x) (hw : ∀ σ, storeOf σ i = none) :
    p'.mem = p.mem := by
  unfold stepInsn at h
  split at h
  · cases h
  split at h
  · cases h
  rw [hi] at h
  dsimp only at h
  cases i <;> dsimp only at h <;>
    first
      | exact absurd rfl (hs _)
      | (have := hw default; simp [storeOf] at this; done)
      | (cases h; rfl)
      | (repeat' split at h) <;> first | (cases h; done) | (cases h; rfl)

theorem step_store (hg : Q.cfg.enableStackFrameGaps = false) {i : Insn} {p p' : VmState} (h : stepInsn Q sys p = .cont p') (hi : Q.insns[p.pc]! = some i) {σ : KSt} {ρ : Vals} {m : GuestMem}
    (hr : KRel L σ ρ m p) {w : MemWidth} {a x : Vl} (hs : storeOf σ i = some (w, some a, some x)) :
    a.ok ρ.size = true ∧ x.ok ρ.size = true ∧ p.mem.store w (a.ev ρ) (x.ev ρ) = some p'.mem := by
  unfold stepInsn at h
  split at h
  · cases h
  split at h
  · cases h
  rw [hi] at h
  dsimp only at h
  cases i <;> simp only [storeOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs
  case stx w' d s off =>
    obtain ⟨rfl, h1, h2⟩ := hs
    obtain ⟨a1, a2⟩ := (hr.reg' d).plus (offV off) _ h1
    obtain ⟨x1, x2⟩ := hr.reg' s _ h2
    dsimp only at h
    split at h
    · cases h
    · rename_i q hq
      cases h
      rw [store_cfg hg] at hq
      exact ⟨a1, x1, by rw [← a2, ← x2]; exact hq⟩
  case stImm w' d off imm =>
    obtain ⟨rfl, h1, rfl⟩ := hs
    obtain ⟨a1, a2⟩ := (hr.reg' d).plus (offV off) _ h1
    dsimp only at h
    split at h
    · cases h
    · rename_i q hq
      cases h
      rw [store_cfg hg] at hq
      exact ⟨a1, rfl, by rw [← a2]; exact hq⟩

/-! ## What may be changed -/

theorem clear_sound {s : QSt} {ρ : Vals} (hb : ∀ b ∈ s.st.bnds, BndIs ρ b) {a : Vl} {n : Nat} (h : s.clear Y a n = true) :
    (a.ev ρ).toNat + n ≤ 2 ^ 64 ∧ ((a.ev ρ).toNat + n ≤ Y.jnl.toNat ∨ Y.jEnd ≤ (a.ev ρ).toNat) := by
  unfold QSt.clear at h
  split at h
  · rename_i l u hs
    rw [decide_eq_true_eq] at h
    have := span_sound hb hs
    omega
  · cases h

/-- What the check lets a store or a call change is outside the journal, and the code's own or in a pair. -/
theorem may_sound {s : QSt} {ρ : Vals} {m : GuestMem} {q : VmState} (h : QRel L Y m₀ s ρ m q) {es : List (UInt64 × UInt64)} (hJ : Jnl L Y m₀ es q.mem)
    (hl : ∀ b ∈ s.logged, b.ok ρ.size = true ∧ ∃ e ∈ es, e.1 = b.ev ρ ∧ e.1 ≠ 0) {a : Vl} {n : Nat} (hm : s.may L Y a n = true) :
    ∀ x, (a.ev ρ).toNat ≤ x → x < (a.ev ρ).toNat + n → (x < Y.jnl.toNat ∨ Y.jEnd ≤ x) ∧ (OwnAddr L x ∨ ∃ e ∈ es, e.1 ≠ 0 ∧ On e x) := by
  intro x h1 h2
  unfold QSt.may at hm
  rw [Bool.and_eq_true, Bool.or_eq_true] at hm
  obtain ⟨hc, hm⟩ := hm
  obtain ⟨c1, c2⟩ := clear_sound h.rel.bnds hc
  refine ⟨by omega, ?_⟩
  rcases hm with hm | hm
  · left
    unfold QSt.mine at hm
    split at hm
    · rename_i l u hs
      have := span_sound h.rel.bnds hs
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
      unfold OwnAddr
      omega
    · cases hm
  · right
    unfold QSt.saved at hm
    rw [List.all_eq_true] at hm
    have hi := hm (x - (a.ev ρ).toNat) (List.mem_range.mpr (by omega))
    rw [List.any_eq_true] at hi
    obtain ⟨b, hb, hi⟩ := hi
    split at hi
    · rename_i d hd
      rw [decide_eq_true_eq] at hi
      obtain ⟨-, e, he, he1, he0⟩ := hl b hb
      refine ⟨e, he, he0, ?_⟩
      have hev := Vl.behind_ev hd ρ
      rw [Vl.ev_plus] at hev
      have ht := congrArg UInt64.toNat hev
      have hx : ((x - (a.ev ρ).toNat).toUInt64).toNat = x - (a.ev ρ).toNat := by
        show (UInt64.ofNat _).toNat = _
        exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; have := (a.ev ρ).toNat_lt; omega)
      rw [UInt64.toNat_add, UInt64.toNat_add, hx, show (a.ev ρ).toNat + (x - (a.ev ρ).toNat) = x by omega, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)] at ht
      obtain ⟨ix, o, hp, -⟩ := hJ.takes.spot e (List.mem_filter.mpr ⟨he, by simpa using he0⟩)
      obtain ⟨p1, p2, -⟩ := place_spec hp
      have hF := h.rel.world.fits ix
      have e8 : (8 : UInt64).toNat = 8 := rfl
      rw [← he1, Nat.mod_eq_of_lt (by omega)] at ht
      exact ⟨by omega, by omega⟩
    · cases hi

/-! ## Stores -/

/-- The first word of the next pair is at `top`, the second eight bytes behind. -/
theorem top_at (hY : Y.wf L = true) {s : QSt} {ρ : Vals} {k : Nat} (h : (s.top.ev ρ).toNat = Y.jnl.toNat + 16 * k) (hk : k < Y.pairs) :
    s.top.ev ρ = Y.at (2 * k) ∧ (s.top.plus 8).ev ρ = Y.at (2 * k + 1) := by
  have h1 := (Lay.at_spec hY (i := 2 * k) (by omega)).1
  have h2 := (Lay.at_spec hY (i := 2 * k + 1) (by omega)).1
  have e1 : s.top.ev ρ = Y.at (2 * k) := UInt64.toNat_inj.mp (by rw [h1]; omega)
  refine ⟨e1, UInt64.toNat_inj.mp ?_⟩
  have := (Y.at (2 * k + 1)).toNat_lt
  rw [Vl.ev_plus, UInt64.toNat_add, h2, h, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pair_sound {s s' : QSt} {ρ : Vals} (hb : ∀ b ∈ s.st.bnds, BndIs ρ b) {a : Vl} (h : s.pair Y a = some s') {k : Nat} (ht : (s.top.ev ρ).toNat = Y.jnl.toNat + 16 * k) :
    s' = { s with top := s.top.plus 16, logged := a :: s.logged } ∧ k < Y.pairs ∧ a.ev ρ ≠ 0 ∧ ((a.ev ρ).toNat + 8 ≤ Y.jnl.toNat ∨ Y.jEnd ≤ (a.ev ρ).toNat) := by
  unfold QSt.pair at h
  split at h
  · rename_i l u la _ h1 h2
    split at h
    · rename_i hc
      cases h
      obtain ⟨c1, c2, c3, c4⟩ := hc
      have g1 := span_sound hb h1
      have g2 := span_sound hb h2
      refine ⟨rfl, by unfold Lay.jEnd at c2; omega, fun e => ?_, (clear_sound hb c4).2⟩
      rw [e, show (0 : UInt64).toNat = 0 from rfl] at g2; omega
    · cases h
  · cases h

/-- **A store that the check lets pass** keeps the journal good. `q'`: the state behind it. -/
theorem store_sound (hY : Y.wf L = true) {s s' : QSt} {σ' : KSt} {ρ ρ' : Vals} {m m' : GuestMem} {q q' : VmState} (h : QRel L Y m₀ s ρ m q) (hgr : Grows ρ ρ') {w : MemWidth} {a x : Vl}
    (hc : s.store L Y σ' w a x = some s') (hx : x.ok ρ.size = true) (hs : q.mem.store w (a.ev ρ) (x.ev ρ) = some q'.mem) (hk : KRel L σ' ρ' m' q')
    (hz : Y.free = true → ∀ a, InStale Y.own a → ZeroAt m' a) : QRel L Y m₀ s' ρ' m' q' ∧ s'.st = σ' := by
  unfold QSt.store at hc
  by_cases hf : Y.free = true
  · rw [ite_eq_left hf] at hc
    cases hc
    exact ⟨⟨hk, (hgr _ h.top).1, .inl hf, hz⟩, rfl⟩
  rw [ite_eq_right hf] at hc
  obtain ⟨es, hJ, ht, hl⟩ := h.jnl.resolve_left hf
  split at hc
  · rename_i e
    split at hc
    · rename_i hcond
      obtain ⟨rfl, h1, h2⟩ := hcond
      rw [Option.map_eq_some_iff] at hc
      obtain ⟨r, hr, rfl⟩ := hc
      obtain ⟨rfl, hk', h0, haw⟩ := pair_sound h.rel.bnds hr ht
      obtain ⟨t1, t2⟩ := top_at hY ht hk'
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
      rw [hy] at h2
      have l1 := (find_sound h.rel.cells hy).2
      have l2 := (find_sound h.rel.cells h2.symm).2
      rw [e, t1] at hs
      rw [t2] at l2
      have hJ' := hJ.full hY h.rel.world.apart hk' h0 haw l2 l1 hs
      obtain ⟨g1, g2⟩ := hgr _ h.top
      refine ⟨⟨hk, Vl.ok_plus _ g1, .inr ⟨_, hJ', ?_, fun b hb => ?_⟩, hz⟩, rfl⟩
      · dsimp only
        have := (Lay.at_spec hY (i := 2 * es.length) (by omega)).1
        have hY' := Lay.wf_end hY
        unfold Lay.jEnd at hY'
        rw [Vl.ev_plus, g2, UInt64.toNat_add, ht, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
        simp; omega
      · rcases List.mem_cons.mp hb with rfl | hb
        · obtain ⟨b1, b2⟩ := hgr _ hx
          exact ⟨b1, (_, _), List.mem_append_right _ (List.mem_singleton_self _), b2.symm, h0⟩
        · obtain ⟨b1, b2⟩ := hgr _ (hl b hb).1
          obtain ⟨e, he, e1, e2⟩ := (hl b hb).2
          exact ⟨b1, e, List.mem_append_left _ he, by rw [b2]; exact e1, e2⟩
    · cases hc
  · split at hc
    · rename_i hcond
      cases hc
      have keep : Jnl L Y m₀ es q'.mem → QRel L Y m₀ { s with st := σ' } ρ' m' q' := by
        intro hJ'
        obtain ⟨g1, g2⟩ := hgr _ h.top
        exact ⟨hk, g1, .inr ⟨es, hJ', by dsimp only; rw [g2]; exact ht, fun b hb => ⟨(hgr _ (hl b hb).1).1, by rw [(hgr _ (hl b hb).1).2]; exact (hl b hb).2⟩⟩, hz⟩
      refine ⟨keep ?_, rfl⟩
      rw [Bool.or_eq_true] at hcond
      rcases hcond with hc | hc
      · refine hJ.change hY (store_rel hs) (fun y hy => may_sound h hJ hl hc y hy.1 hy.2) fun ix hx => store_fixed hs hx
      · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, hr⟩ := hc
        have hk' : es.length < Y.pairs := by
          unfold QSt.room at hr
          split at hr
          · rename_i hsp
            rw [decide_eq_true_eq] at hr
            have := (span_sound h.rel.bnds hsp).2
            unfold Lay.jEnd at hr
            omega
          · cases hr
        rw [(top_at hY ht hk').2] at hs
        exact hJ.half hY hk' hs
    · cases hc

end
end Trjitt.Decompile.Kind
