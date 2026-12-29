import Trjitt.Ir.QuickFrontSame

/-! # From one instruction of `lower` to the next -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n from Trjitt.Ir.FrameWindowScan

/-! ## Inside a macro -/

/-- A slot that a macro covers: where the macro began. -/
theorem reach_from {C : Ctx} (P : C.Ok) : ∀ q, q ≤ C.n → q < reach C.M q → ∃ h op sp, h < q ∧ C.M h = some (op, sp) ∧ reach C.M q = h + sp := by
  intro q
  induction q with
  | zero => intro _ h; exact absurd h (Nat.lt_irrefl _)
  | succ q ih =>
    intro hq h
    rw [reach] at h ⊢
    by_cases h1 : q < reach C.M q
    · rw [ite_eq_left h1] at h ⊢
      obtain ⟨x, op, sp, a1, a2, a3⟩ := ih (by omega) h1
      exact ⟨x, op, sp, by omega, a2, a3⟩
    · rw [ite_eq_right h1] at h ⊢
      cases hm : C.M q with
      | none => rw [hm] at h; dsimp only at h; omega
      | some x => exact ⟨q, x.1, x.2, by omega, hm, rfl⟩

theorem inside {C : Ctx} (P : C.Ok) {q : Nat} (hq : q ≤ C.n) (h : q < reach C.M q) : q < C.n ∧ C.L.test q = false ∧ (regsT C.T q &&& 15) < 10 ∧
    (opcT C.T q = 0x07 ∨ opcT C.T q = 0x67 ∨ opcT C.T q = 0x77 ∨ opcT C.T q = 0xc7 ∨ opcT C.T q = 0x57) := by
  obtain ⟨x, op, sp, a1, a2, a3⟩ := reach_from P q hq h
  have hx : x < C.n := by omega
  rcases Ctx.M_cases P hx with ⟨e, _⟩ | ⟨op', sp', e, hop, m⟩
  · rw [e] at a2; cases a2
  rw [e] at a2; cases a2
  obtain ⟨b1, b2, b3, b4⟩ := m.tail q a1 (by omega)
  have h0 : opcT C.T x ≠ 0 := by rcases hop with h | h | h <;> rw [h] <;> decide
  obtain ⟨_, _, _, _, _, f⟩ := form C.ver (P.fine x hx) h0
  obtain ⟨_, e, hd⟩ := f.head hop
  exact ⟨b1, b2, by rw [b3, ← e]; exact hd, b4⟩

theorem outside {C : Ctx} (P : C.Ok) {q : Nat} (hq : q ≤ C.n) (h : opcT C.T q ≠ 0x07 ∧ opcT C.T q ≠ 0x67 ∧ opcT C.T q ≠ 0x77 ∧ opcT C.T q ≠ 0xc7 ∧ opcT C.T q ≠ 0x57) : reach C.M q ≤ q := by
  apply Classical.byContradiction
  intro hc
  rcases (inside P hq (by omega)).2.2.2 with e | e | e | e | e
  · exact h.1 e
  · exact h.2.1 e
  · exact h.2.2.1 e
  · exact h.2.2.2.1 e
  · exact h.2.2.2.2 e

theorem reach_same {M : Nat → Option (IrOpView × Nat)} {q : Nat} (h : M q = none ∨ q < reach M q) : reach M (q + 1) = reach M q := by
  rw [reach]
  by_cases h1 : q < reach M q
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1, h.resolve_right h1]

theorem wait_none {C : Ctx} {q : Nat} (h : C.M q = none ∨ q < reach C.M q) : C.wait q = (C.F q, (C.S q).2) := by
  unfold Ctx.wait withMac headOp
  by_cases h1 : q < reach C.M q
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1, h.resolve_right h1]; rfl

theorem M_none {C : Ctx} (P : C.Ok) {q : Nat} (hq : q < C.n) (h : opcT C.T q ≠ 0xbf ∧ opcT C.T q ≠ 0x67 ∧ opcT C.T q ≠ 0x77) : C.M q = none := by
  rcases Ctx.M_cases P hq with ⟨e, _⟩ | ⟨_, _, _, hop, _⟩
  · exact e
  · rcases hop with e | e | e
    · exact absurd e h.1
    · exact absurd e h.2.1
    · exact absurd e h.2.2

section
variable {C : Ctx} {p1 : PackedIrProg} {mprot : BitSet} {W : Walk p1 mprot} {R s : Lowered p1 mprot} {pc g b : UInt32} {m lw : UInt64} {t out : ByteArray}

/-- The invariant behind an instruction of one slot. -/
theorem Inv.next (P : C.Ok) (I : Inv C W R pc m lw g t out b s) (hpc : pc.toNat < C.n)
    (hl : C.L.test pc.toNat = true → b.toNat < pc.toNat → quickLoadContinuation C.L s.1 pc = true)
    (hw : ∀ q < C.n, q / 64 = pc.toNat / 64 → bit lw q.toUInt32.toUInt64 = C.L.test q) (h18 : opcT C.T pc.toNat ≠ 0x18)
    {m' : UInt64} {t' out' : ByteArray} {g' : UInt32} (hrel : RelA m' t' (C.env (pc.toNat + 1))) (hlow : m'.toUInt16.toNat < 1024) (ht : 2144 ≤ t'.size)
    (hmac : max (pc.toNat + 1) (m' ▷ 32).toNat = max (pc.toNat + 1) (reach C.M (pc.toNat + 1)))
    (hsz : out'.size = 16 * C.n) (hout : ∀ q < C.n, (loW out' q, hiW out' q) = if q = pc.toNat then C.wait pc.toNat else (loW out q, hiW out q))
    (hg : g' = if g.toNat = C.n ∧ isCand C.win10 (C.F pc.toNat) = true then pc else g) :
    Inv C W R (pc + 1) m' lw g' t' out' b s := by
  have hn := P.small
  have p1' : (pc + 1).toNat = pc.toNat + 1 := add_nat (k := 1) (by decide) (by omega)
  have ble := I.ble
  refine ⟨by rw [p1']; omega, ?_, by rw [p1']; exact hrel, hlow, ht, ?_, by rw [p1']; exact hmac, hsz, ?_, ?_, ?_, I.at', by rw [p1']; omega, I.sfold, I.sdone, ?_, ?_, ?_⟩ <;>
    try rw [p1']
  · intro h h0
    have := ((P.fine _ h).half h0).2
    rw [Nat.add_sub_cancel] at this; exact h18 this
  · intro h q hq hq2; exact hw q hq (by omega)
  · intro q h1 h2; rw [hout q h2, ite_eq_right (by omega)]; exact I.zero q (by omega) h2
  · intro q h1 h2
    rw [hout q (by omega)]
    by_cases e : q = pc.toNat
    · rw [ite_eq_left e, e]
    · rw [ite_eq_right e]; exact I.open' q h1 (by omega)
  · intro q h1; rw [hout q (by omega), ite_eq_right (by omega)]; exact I.done q h1
  · intro c h1 h2 h3
    by_cases e : c.toNat = pc.toNat
    · have e : c = pc := UInt32.toNat_inj.mp e
      subst e; exact hl h3 h1
    · exact I.cont c h1 (by omega) h3
  · intro q h1 h2 h3
    subst hg
    by_cases hc : g.toNat = C.n ∧ isCand C.win10 (C.F pc.toNat) = true
    · rw [ite_eq_left hc] at h3
      exact I.none q h1 (by omega) (.inl hc.1)
    · rw [ite_eq_right hc] at h3
      by_cases e : q = pc.toNat
      · subst e
        rcases h3 with h3 | h3
        · exact Bool.eq_false_iff.mpr fun h => hc ⟨h3, h⟩
        · rcases I.first with h | h
          · exact Bool.eq_false_iff.mpr fun h' => hc ⟨h, h'⟩
          · omega
      · exact I.none q h1 (by omega) h3
  · subst hg
    by_cases hc : g.toNat = C.n ∧ isCand C.win10 (C.F pc.toNat) = true
    · rw [ite_eq_left hc]; exact .inr ⟨ble, by omega⟩
    · rw [ite_eq_right hc]
      rcases I.first with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩

theorem half_wait (P : C.Ok) {q : Nat} (hq : q < C.n) (h : opcT C.T q = 0) : C.wait q = (0, 0) ∧ isCand C.win10 (C.F q) = false := by
  have hF : C.F q = 0 := by unfold Ctx.F; rw [Ctx.S_zero P h]; exact fr_plain (by decide) (fun x => absurd x.2.1 (by decide))
  refine ⟨?_, by rw [hF]; unfold isCand; rw [ev_none (by decide)]; rfl⟩
  rw [wait_none (.inl (M_none P hq (by rw [h]; decide))), hF, Ctx.S_zero P h]

/-- The invariant behind an `lddw`. -/
theorem Inv.next2 (P : C.Ok) (I : Inv C W R pc m lw g t out b s) (h18 : opcT C.T pc.toNat = 0x18) (hpc : pc.toNat < C.n)
    (hl : C.L.test pc.toNat = true → b.toNat < pc.toNat → quickLoadContinuation C.L s.1 pc = true) {lw' : UInt64}
    (hw : (pc.toNat + 2) % 64 ≠ 0 → ∀ q < C.n, q / 64 = (pc.toNat + 2) / 64 → bit lw' q.toUInt32.toUInt64 = C.L.test q)
    {m' : UInt64} {out' : ByteArray} (hrel : RelA m' t (C.env (pc.toNat + 2))) (hlow : m'.toUInt16.toNat < 1024) (hm : max pc.toNat (m' ▷ 32).toNat = max pc.toNat (reach C.M pc.toNat))
    (hsz : out'.size = 16 * C.n) (hout : ∀ q < C.n, (loW out' q, hiW out' q) = if q = pc.toNat then C.S pc.toNat else (loW out q, hiW out q)) :
    Inv C W R (pc + 2) m' lw' g t out' b s := by
  have hn := P.small
  obtain ⟨hn1, h1z⟩ := (P.fine _ hpc).wide h18
  have p2' : (pc + 2).toNat = pc.toNat + 2 := add_nat (k := 2) (by decide) (by omega)
  have ble := I.ble
  have hM : C.M pc.toNat = Option.none := M_none P hpc (by rw [h18]; decide)
  have hM1 : C.M (pc.toNat + 1) = Option.none := M_none P hn1 (by rw [h1z]; decide)
  have hr : reach C.M (pc.toNat + 2) = reach C.M pc.toNat := by rw [show pc.toNat + 2 = pc.toNat + 1 + 1 from rfl, reach_same (.inl hM1), reach_same (.inl hM)]
  have hr0 : reach C.M pc.toNat ≤ pc.toNat := outside P (by omega) (by rw [h18]; decide)
  have h0 : opcT C.T pc.toNat ≠ 0 := by rw [h18]; decide
  have hk : ¬ kindE C.ver (opcT C.T pc.toNat) < 3 := by rw [(kindOk C.ver _).k14.mpr h18]; decide
  have hF : C.F pc.toNat = (C.S pc.toNat).1 ∧ isCand C.win10 (C.F pc.toNat) = false := by
    obtain ⟨tag, sub, d, x, off, f⟩ := Ctx.S_form P hpc h0
    have ht : IrOpView.byte0 (C.S pc.toNat).1 = 6 := by rw [f.word, IrOpView.byte0_packLo]; exact f.wide.mpr h18
    have e : C.F pc.toNat = (C.S pc.toNat).1 := fr_plain (by rw [ht]; decide) (fun x => by have := x.2.1; rw [ht] at this; exact absurd this (by decide))
    exact ⟨e, by rw [e]; unfold isCand; rw [ev_none (by rw [ht]; decide)]; rfl⟩
  have hwait : C.wait pc.toNat = C.S pc.toNat := by rw [wait_none (.inl hM), hF.1]
  obtain ⟨hw1, hc1⟩ := half_wait P hn1 h1z
  refine ⟨by rw [p2']; omega, ?_, by rw [p2']; exact hrel, hlow, I.tsize, by rw [p2']; exact hw, ?_, hsz, ?_, ?_, ?_, I.at', by rw [p2']; omega, I.sfold, I.sdone, ?_, ?_, ?_⟩ <;>
    try rw [p2']
  · intro h h0'
    have := ((P.fine _ h).half h0').2
    rw [show pc.toNat + 2 - 1 = pc.toNat + 1 by omega, h1z] at this; exact absurd this (by decide)
  · rw [hr]; omega
  · intro q h1 h2; rw [hout q h2, ite_eq_right (by omega)]; exact I.zero q (by omega) h2
  · intro q h1 h2
    rw [hout q (by omega)]
    by_cases e : q = pc.toNat
    · rw [ite_eq_left e, e, hwait]
    · rw [ite_eq_right e]
      by_cases e1 : q = pc.toNat + 1
      · subst e1; rw [hw1]; exact I.zero _ (by omega) hn1
      · exact I.open' q h1 (by omega)
  · intro q h1; rw [hout q (by omega), ite_eq_right (by omega)]; exact I.done q h1
  · intro c h1 h2 h3
    by_cases e : c.toNat = pc.toNat
    · have e : c = pc := UInt32.toNat_inj.mp e
      subst e; exact hl h3 h1
    · by_cases e1 : c.toNat = pc.toNat + 1
      · rw [e1] at h3; exact absurd h1z (P.leadOp _ hn1 h3)
      · exact I.cont c h1 (by omega) h3
  · intro q h1 h2 h3
    by_cases e : q = pc.toNat
    · subst e; exact hF.2
    by_cases e1 : q = pc.toNat + 1
    · subst e1; exact hc1
    · exact I.none q h1 (by omega) h3
  · rcases I.first with h | h
    · exact .inl h
    · exact .inr ⟨h.1, by omega⟩

end
end Trjitt.Ir.QuickFront.Fuse
