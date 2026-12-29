import Trjitt.Ir.QuickFrontAsk

/-! # The question of `goesOn` has main's answer -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n from Trjitt.Ir.FrameWindowScan

theorem withMac_cases {C : Ctx} (P : C.Ok) {q : Nat} (hq : q < C.n) (w : UInt64 × UInt64) :
    withMac C.M w q = w ∨ (IrOpView.byte0 (withMac C.M w q).1 = 29 ∧ (IrOpView.byte0 (C.S q).1 = 1 ∨ IrOpView.byte0 (C.S q).1 = 2)) := by
  unfold withMac
  cases hh : headOp C.M q with
  | none => exact .inl rfl
  | some op =>
    right
    unfold headOp at hh
    split at hh
    · cases hh
    rcases Ctx.M_cases P hq with ⟨e, _⟩ | ⟨op', sp, e, hop, m⟩
    · rw [e] at hh; cases hh
    rw [e] at hh; cases hh
    have h0 : opcT C.T q ≠ 0 := by rcases hop with h | h | h <;> rw [h] <;> decide
    obtain ⟨tag, sub, d, s, off, f⟩ := Ctx.S_form P hq h0
    obtain ⟨ht, _⟩ := f.head hop
    obtain ⟨k, sp', s', _, _, _, _, hmac⟩ := m.form
    show IrOpView.byte0 op'.encodeSlot.1 = 29 ∧ _
    refine ⟨by rw [m.enc]; dsimp only; rw [hmac]; unfold macWord; rw [IrOpView.byte0_packLo], ?_⟩
    rw [f.word, IrOpView.byte0_packLo]; exact ht

/-- What lowering accesses to the frame does to the tag. -/
theorem F_tag (C : Ctx) (q : Nat) : C.F q = (C.S q).1 ∨
    ((IrOpView.byte0 (C.F q) = 20 ∨ IrOpView.byte0 (C.F q) = 21 ∨ IrOpView.byte0 (C.F q) = 22 ∨ IrOpView.byte0 (C.F q) = 23) ∧
     ((IrOpView.byte0 (C.S q).1 - 7 < 3 ∧ baseW (C.S q).1 = 10) ∨ IrOpView.byte0 (C.S q).1 = 1)) := by
  unfold Ctx.F
  by_cases h : IrOpView.byte0 (C.S q).1 - 7 < 3
  · by_cases f : baseW (C.S q).1 = 10 ∧ frameMin C.ver C.cfg ≤ fusedOff (C.S q).1 ∧ fusedOff (C.S q).1 ≤ negWidth (IrOpView.byte1 (C.S q).1)
    · right
      rw [fr_frame h f.1 f.2.1 f.2.2, IrOpView.byte0_packLo]
      refine ⟨?_, .inl ⟨h, f.1⟩⟩
      rcases three_tags h with e | e | e <;> rw [e] <;> decide
    · exact .inl (fr_far h f)
  · by_cases b : C.ver.manualStackFrameBump = true ∧ IrOpView.byte0 (C.S q).1 = 1 ∧ IrOpView.byte2 (C.S q).1 = 10
    · right
      rw [fr_bump b.1 b.2.1 b.2.2]
      exact ⟨.inl (by decide), .inr b.2.1⟩
    · exact .inl (fr_plain h b)

theorem F_load (C : Ctx) (q : Nat) : (isL (C.F q) → isL (C.S q).1) ∧ (isL (C.S q).1 → C.F q = (C.S q).1) := by
  rcases F_tag C q with h | ⟨h1, h2⟩
  · exact ⟨fun h' => h ▸ h', fun _ => h⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h, _⟩ := h
      rw [h] at h1; exact absurd h1 (by decide)
    · obtain ⟨a, b⟩ := h
      rcases h2 with ⟨_, h2⟩ | h2
      · unfold baseW at h2
        rw [a] at h2
        have h2 : IrOpView.byte3 (C.S q).1 = 10 := h2
        rw [h2] at b; exact absurd b (by decide)
      · rw [a] at h2; exact absurd h2 (by decide)

section
variable {C : Ctx} {p1 : PackedIrProg} {mprot : BitSet} {W : Walk p1 mprot} {R s : Lowered p1 mprot} {pc g b : UInt32} {m lw : UInt64} {t out : ByteArray}

/-- The slots in front of `pc`, in `lower` and in main's slab: the same loads that count, with the same words. -/
theorem loads_same (P : C.Ok) (I : Inv C W R pc m lw g t out b s) {q : Nat} (hq : q < pc.toNat) :
    (isL (loW out q) → isL (loW s.1 q)) ∧ (isL (loW s.1 q) → loW out q = loW s.1 q) := by
  have hqn : q < C.n := by have := I.le; omega
  by_cases hb : q < b.toNat
  · have hd := congrArg Prod.fst (I.done q hb)
    refine ⟨fun h => ?_, fun h => absurd h.2 (I.sdone q hb h.1)⟩
    rcases withMac_cases P hqn (loW s.1 q, hiW s.1 q) with e | ⟨e, _⟩
    · rw [e] at hd; have hd : loW out q = loW s.1 q := hd; rw [hd] at h; exact h
    · rw [← hd] at e; rw [h.1] at e; exact absurd e (by decide)
  · have ho := congrArg Prod.fst (I.open' q (by omega) hq)
    have hs := congrArg Prod.fst (I.sfold q (by omega) hqn)
    have ho : loW out q = (C.wait q).1 := ho
    have hs : loW s.1 q = (C.S q).1 := hs
    rw [ho, hs]
    obtain ⟨f1, f2⟩ := F_load C q
    rcases Ctx.wait_facts P hqn with e | ⟨e, e2, _⟩
    · rw [e]; exact ⟨f1, f2⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h.1] at e; exact absurd e (by decide)
      · rw [h.1] at e2; exact absurd e2 (by decide)

theorem branch_same (P : C.Ok) (I : Inv C W R pc m lw g t out b s) {q : Nat} (hq : q < pc.toNat) (hb : b.toNat ≤ q) :
    (IrOpView.byte0 (loW out q) < 11 || IrOpView.byte0 (loW out q) > 14) = (IrOpView.byte0 (loW s.1 q) < 11 || IrOpView.byte0 (loW s.1 q) > 14) := by
  have hqn : q < C.n := by have := I.le; omega
  have ho : loW out q = (C.wait q).1 := congrArg Prod.fst (I.open' q hb hq)
  have hs : loW s.1 q = (C.S q).1 := congrArg Prod.fst (I.sfold q hb hqn)
  rw [ho, hs]
  rcases Ctx.wait_facts P hqn with e | ⟨e, e2, _⟩
  · rw [e]
    show (IrOpView.byte0 (C.F q) < 11 || IrOpView.byte0 (C.F q) > 14) = _
    rcases F_tag C q with h | ⟨h1, h2⟩
    · rw [h]
    · have x : (IrOpView.byte0 (C.F q) < 11 || IrOpView.byte0 (C.F q) > 14) = true := by rcases h1 with h | h | h | h <;> rw [h] <;> decide
      have y : (IrOpView.byte0 (C.S q).1 < 11 || IrOpView.byte0 (C.S q).1 > 14) = true := by
        rcases h2 with ⟨h, _⟩ | h
        · rcases three_tags h with e | e | e <;> rw [e] <;> decide
        · rw [h]; decide
      rw [x, y]
  · rw [e]; rcases e2 with h | h <;> rw [h] <;> decide

/-- **`goesOn` answers as main does.** -/
theorem goes_same (P : C.Ok) (I : Inv C W R pc m lw g t out b s) (hs : s.1.size = 16 * C.n) (hpc : pc.toNat < C.n) (hbp : b.toNat < pc.toNat) (hb : (table C.ver).size = 1024)
    {bar : ByteArray} {mc : UInt64} (hr : RelA mc t (C.cur pc.toNat)) (hbar : ∀ q < C.n, bitAt bar q.toUInt32 = bitAt (if C.hcr then C.lead else C.barr) q.toUInt32) :
    goesOn C.T (table C.ver) hb C.lead bar t out C.n.toUInt32 pc mc = quickLoadContinuation C.L s.1 pc := by
  rw [ask_go P I.size hpc (I.op hpc) hb hr hbar, main_go hs P.small hpc]
  by_cases h2 : pc.toNat < 2 ∨ C.n < pc.toNat + 2
  · rw [ite_eq_left h2, ite_eq_left h2]
  rw [ite_eq_right h2, ite_eq_right h2]
  have e : ∀ q, pc.toNat ≤ q → q < C.n → loW s.1 q = (C.S q).1 := fun q h1 h2 => congrArg Prod.fst (I.sfold q (by omega) h2)
  rw [e pc.toNat (Nat.le_refl _) hpc, e (pc.toNat + 1) (by omega) (by omega), go_branch (branch_same P I (q := pc.toNat - 1) (by omega) (by omega))]
  obtain ⟨a1, a2⟩ := loads_same P I (q := pc.toNat - 2) (by omega)
  by_cases hl : isL (loW s.1 (pc.toNat - 2))
  · rw [a2 hl]
    by_cases h3 : pc.toNat < 3 ∨ C.n < pc.toNat + 3
    · rw [decide_eq_true h3]; exact go_out
    · obtain ⟨c1, c2⟩ := loads_same P I (q := pc.toNat - 3) (by omega)
      rw [e (pc.toNat + 2) (by omega) (by omega)]
      by_cases hf : isL (loW s.1 (pc.toNat - 3))
      · rw [c2 hf]
      · rw [go_first hf, go_first (fun h => hf (c1 h))]; exact go_out
  · rw [go_last hl, go_last (fun h => hl (a1 h))]

end
end Trjitt.Ir.QuickFront.Fuse
