import Trjitt.Ir.QuickFrontForm

/-! # Slot by slot: the fold, the frame, the macros -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.foldBaseOff from Trjitt.Ir.StackAliasFold

theorem rew_none {ver : Version} {a : Bool} {e : AliasEnv} {lo hi : UInt64} (h : ¬ IrOpView.byte0 lo - 7 < 3) : (stepAliasOp ver a e (IrOpView.decodeSlot lo hi)).1 = none := by
  unfold IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag at h ⊢
  split <;> first
    | exact absurd (by decide) h
    | rfl
    | (unfold stepAliasOp; split <;> (try dsimp only) <;> repeat' split
       all_goals first | rfl | contradiction)

/-- A load whose base has fewer than ten below it. -/
def isL (w : UInt64) : Prop := IrOpView.byte0 w = 7 ∧ IrOpView.byte3 w < 10

namespace Ctx
variable {C : Ctx}

theorem S_zero (_P : C.Ok) {q : Nat} (h : opcT C.T q = 0) : C.S q = (0, 0) := by
  unfold S folded s1
  rw [step_empty _ _ h]
  unfold slot0; simp only [h, ↓reduceIte]

theorem S_plain (P : C.Ok) {q : Nat} (hq : q < C.n) (h0 : opcT C.T q ≠ 0) (hk : ¬ kindE C.ver (opcT C.T q) < 3) : C.S q = slot0 C.ver C.T C.n q := by
  obtain ⟨tag, sub, d, s, off, f⟩ := form C.ver (P.fine q hq) h0
  unfold S folded s1 op0
  rw [rew_none (by rw [f.word, IrOpView.byte0_packLo]; exact f.other hk)]

/-- An access goes where the lifted slot says, or to `r10` itself. -/
theorem S_acc (P : C.Ok) {q : Nat} (hq : q < C.n) (h0 : opcT C.T q ≠ 0) (hk : kindE C.ver (opcT C.T q) < 3) :
    C.S q = slot0 C.ver C.T C.n q ∨ ∃ off, C.S q = (IrOpView.packLo (kindE C.ver (opcT C.T q) + 7) (subE C.ver (opcT C.T q)) (if kindE C.ver (opcT C.T q) = 0 then regsT C.T q &&& 15 else 10)
      (if kindE C.ver (opcT C.T q) = 0 then 10 else if kindE C.ver (opcT C.T q) = 1 then regsT C.T q ▷ 4 else 0) off 0, (slot0 C.ver C.T C.n q).2) := by
  have he := P.entryOk hq h0
  obtain ⟨-, hs, -⟩ := (kindOk C.ver (opcT C.T q)).acc hk he
  have ks : kindE C.ver (opcT C.T q) = 0 ∨ kindE C.ver (opcT C.T q) = 1 ∨ kindE C.ver (opcT C.T q) = 2 := u8_all (P := fun k => k < 3 → k = 0 ∨ k = 1 ∨ k = 2) (by decide +kernel) _ hk
  unfold S folded s1 op0
  rcases ks with k | k | k <;> rw [k]
  · rw [slot_load h0 he k]
    unfold IrOpView.decodeSlot
    simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo, stepAliasOp]
    cases foldBaseOff (curAt (srcProg C.ver C.cfg C.T C.n C.entry C.lead C.slots) ⟨C.n, C.barr⟩ C.hcr q) (regsT C.T q ▷ 4) (Int16.ofUInt16 (offT C.T q)) with
    | none => exact .inl rfl
    | some off => refine .inr ⟨off.toUInt16, ?_⟩; simp only [Option.map_some, IrOpView.encodeSlot, width_id hs]; rfl
  · rw [slot_store h0 he k]
    unfold IrOpView.decodeSlot
    simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo, stepAliasOp]
    cases foldBaseOff (curAt (srcProg C.ver C.cfg C.T C.n C.entry C.lead C.slots) ⟨C.n, C.barr⟩ C.hcr q) (regsT C.T q &&& 15) (Int16.ofUInt16 (offT C.T q)) with
    | none => exact .inl rfl
    | some off => refine .inr ⟨off.toUInt16, ?_⟩; simp only [Option.map_some, IrOpView.encodeSlot, width_id hs]; rfl
  · rw [slot_storeImm h0 he k]
    unfold IrOpView.decodeSlot
    simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo, stepAliasOp, word0_u32]
    cases foldBaseOff (curAt (srcProg C.ver C.cfg C.T C.n C.entry C.lead C.slots) ⟨C.n, C.barr⟩ C.hcr q) (regsT C.T q &&& 15) (Int16.ofUInt16 (offT C.T q)) with
    | none => exact .inl rfl
    | some off => refine .inr ⟨off.toUInt16, ?_⟩; simp only [Option.map_some, IrOpView.encodeSlot, width_id hs, hi_word]; rfl

theorem S_form (P : C.Ok) {q : Nat} (hq : q < C.n) (h0 : opcT C.T q ≠ 0) : ∃ tag sub d s off, Form C.ver C.T q (C.S q).1 (C.S q).2 tag sub d s off := by
  by_cases hk : kindE C.ver (opcT C.T q) < 3
  · have he := P.entryOk hq h0
    obtain ⟨tag, sub, d, s, off, f⟩ := form C.ver (P.fine q hq) h0
    rcases S_acc P hq h0 hk with h | ⟨off', h⟩
    · rw [h]; exact ⟨tag, sub, d, s, off, f⟩
    · have ht := (f.acc hk).1
      obtain ⟨-, hs, -⟩ := (kindOk C.ver (opcT C.T q)).acc hk he
      have ks : kindE C.ver (opcT C.T q) = 0 ∨ kindE C.ver (opcT C.T q) = 1 ∨ kindE C.ver (opcT C.T q) = 2 := u8_all (P := fun k => k < 3 → k = 0 ∨ k = 1 ∨ k = 2) (by decide +kernel) _ hk
      have h7 : tag - 7 < 3 := by rw [ht]; rcases ks with k | k | k <;> rw [k] <;> decide
      have hsrc := P.src10 hq h0
      rw [h, ← ht]
      refine ⟨_, _, _, _, _, rfl, fun _ => ?_, fun _ => ?_, fun _ => ⟨ht, hs⟩, fun h => absurd hk h, fun h => ?_, f.ends', f.le18, f.ne0, f.wide, fun h => ?_, fun h => ?_, f.hi78, f.hi91⟩
      · split
        · rename_i k
          have hd := (P.fine q hq).dst
          rcases hd with hd | hd | ⟨_, hd | hd | hd⟩
          · exact le10 hd
          · exact absurd hd h0
          · rw [k] at hd; exact absurd hd (by decide)
          · rw [k] at hd; exact absurd hd (by decide)
          · rw [(kindOk C.ver _).k9.mpr hd.1] at k; exact absurd k (by decide)
        · decide
      · split
        · decide
        · split; exact hsrc; decide
      · rw [ht] at h
        rcases ks with k | k | k <;> rw [k] at h ⊢ <;> first | rfl | exact absurd h (by decide)
      · have := (f.head h).1; rw [ht] at this
        rcases ks with k | k | k <;> rw [k] at this <;> exact absurd this (by decide)
      · rw [h] at h7; exact absurd h7 (by decide)
  · rw [S_plain P hq h0 hk]; exact form C.ver (P.fine q hq) h0

/-! ## Macros -/

theorem near (P : C.Ok) (q : Nat) : Near C.ver C.T C.lead C.n q C.prog C.B := by
  refine ⟨rfl, P.size, P.small, fun r _ h => P.op h, fun r _ h => ?_, fun r h h0 => P.entryOk h h0⟩
  unfold interiorFree PackedIrProg.isLeader
  have := P.sub r h
  show (!C.L.test r && !C.B.test r) = !C.L.test r
  cases hB : C.B.test r
  · simp
  · rw [this hB]; rfl

/-- Whether a macro begins at `q`. -/
theorem M_cases (P : C.Ok) {q : Nat} (hq : q < C.n) :
    (C.M q = none ∧ (opcT C.T q = 0xbf ∨ opcT C.T q = 0x67 ∨ opcT C.T q = 0x77 → macAt C.T C.lead C.n q = 0)) ∨
    ∃ op sp, C.M q = some (op, sp) ∧ (opcT C.T q = 0xbf ∨ opcT C.T q = 0x67 ∨ opcT C.T q = 0x77) ∧ MacOk C.T C.lead C.n q op sp (macAt C.T C.lead C.n q) := by
  have N := near P q
  by_cases h : opcT C.T q = 0xbf ∨ opcT C.T q = 0x67 ∨ opcT C.T q = 0x77
  · have h0 : opcT C.T q ≠ 0 := by rcases h with h | h | h <;> rw [h] <;> decide
    obtain ⟨_, _, _, _, _, f⟩ := form C.ver (P.fine q hq) h0
    obtain ⟨_, e, hd⟩ := f.head h
    rw [e] at hd
    have A : Agree C.T C.lead C.n q (C.M q) (macAt C.T C.lead C.n q) := by
      rcases h with h | h | h
      · exact match_mov N hq hd (P.src10 hq h0) h
      · exact match_lsh N hq hd h
      · exact match_rsh N hq hd h
    cases hm : C.M q with
    | none => rw [hm] at A; exact .inl ⟨rfl, fun _ => A⟩
    | some x => rw [hm] at A; exact .inr ⟨x.1, x.2, rfl, h, A⟩
  · simp only [not_or] at h
    exact .inl ⟨match_rest (P.entryOk hq) (P.op hq) h.1 h.2.1 h.2.2, fun h' => by rcases h' with e | e | e; exact absurd e h.1; exact absurd e h.2.1; exact absurd e h.2.2⟩

theorem M_span (P : C.Ok) {q : Nat} (hq : q < C.n) (x : IrOpView × Nat) (h : C.M q = some x) : 2 ≤ x.2 := by
  rcases M_cases P hq with ⟨e, _⟩ | ⟨op, sp, e, _, m⟩
  · rw [e] at h; cases h
  · rw [e] at h; cases h
    obtain ⟨_, sp', _, _, h2, h3, _⟩ := m.form
    show 2 ≤ sp
    rw [h3]; rcases h2 with rfl | rfl <;> decide

/-- The word that waits for the windows means to the runs what main's word means, and where it is a macro it is no access and no branch. -/
theorem wait_facts (P : C.Ok) {q : Nat} (hq : q < C.n) : C.wait q = (C.F q, (C.S q).2) ∨
    (IrOpView.byte0 (C.wait q).1 = 29 ∧ (IrOpView.byte0 (C.S q).1 = 1 ∨ IrOpView.byte0 (C.S q).1 = 2) ∧ C.F q = (C.S q).1 ∧ evOf C.win10 (C.wait q).1 = evOf C.win10 (C.F q)) := by
  unfold wait withMac
  cases hh : headOp C.M q with
  | none => exact .inl rfl
  | some op =>
    right
    unfold headOp at hh
    split at hh
    · cases hh
    rcases M_cases P hq with ⟨e, _⟩ | ⟨op', sp, e, hop, m⟩
    · rw [e] at hh; cases hh
    rw [e] at hh; cases hh
    have h0 : opcT C.T q ≠ 0 := by rcases hop with h | h | h <;> rw [h] <;> decide
    have hk3 : ¬ kindE C.ver (opcT C.T q) < 3 := by
      have K := kindOk C.ver (opcT C.T q)
      rcases hop with h | h | h
      · rw [K.k8.mpr h]; decide
      · rw [K.k11.mpr h]; decide
      · rw [K.k12.mpr h]; decide
    obtain ⟨tag, sub, d, s, off, f⟩ := S_form P hq h0
    obtain ⟨ht, hd, hd10⟩ := f.head hop
    obtain ⟨k, sp', s', hk, hsp, _, hs', hmac⟩ := m.form
    dsimp only
    rw [m.enc]
    dsimp only
    rw [hmac]
    rw [← hd] at *
    obtain ⟨_, _, _, _, ev⟩ := mac_read C.win10 hk hsp (le10 hd10) hs'
    have hb : IrOpView.byte0 (C.S q).1 = tag := by rw [f.word, IrOpView.byte0_packLo]
    have h7 : ¬ IrOpView.byte0 (C.S q).1 - 7 < 3 := by rw [hb]; exact f.other hk3
    have hF : C.F q = (C.S q).1 := by
      unfold F
      apply fr_plain h7
      rintro ⟨_, _, h3⟩
      rw [f.word, IrOpView.byte2_packLo] at h3
      rw [h3] at hd10; exact absurd hd10 (by decide)
    refine ⟨by unfold macWord; rw [IrOpView.byte0_packLo], by rw [hb]; exact ht, hF, ?_⟩
    rw [ev, hF, ev_alu (by rw [hb]; rcases ht with h | h <;> rw [h] <;> decide), f.word, IrOpView.byte2_packLo]

/-! ## What main's group theorem asks -/

theorem word_ok (P : C.Ok) {q : Nat} (hq : q < C.n) : WordOk (C.S q).1 (C.S q).2 := by
  by_cases h0 : opcT C.T q = 0
  · rw [S_zero P h0]; exact ⟨by decide, fun _ => by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), ⟨fun _ => rfl, fun _ => z32⟩⟩
  obtain ⟨tag, sub, d, s, off, f⟩ := S_form P hq h0
  have hb : IrOpView.byte0 (C.S q).1 = tag := by rw [f.word, IrOpView.byte0_packLo]
  refine ⟨by rw [hb]; exact f.le18, fun h => ?_, fun h => ?_, fun h1 h2 => ?_, ⟨fun h => f.hi78 (by rwa [hb] at h), fun h => f.hi91 (by rwa [hb] at h)⟩⟩
  · rw [hb] at h; rw [f.word, IrOpView.byte2_packLo, IrOpView.byte3_packLo]; exact ⟨f.dle h, f.sle h⟩
  · rw [hb] at h
    have hk : kindE C.ver (opcT C.T q) < 3 := Classical.byContradiction fun hk => f.other hk h
    rw [f.word, IrOpView.byte1_packLo]
    refine ⟨(f.acc hk).2, ?_⟩
    have := (low48 tag sub d s off 0).2
    simpa using this
  · rw [hb] at h1; rw [f.word, IrOpView.byte2_packLo] at h2; rw [f.word, IrOpView.byte1_packLo]; exact (f.bump h1 h2).1

/-- The words of a group that starts at a leader and ends at one, or with the program. -/
theorem slots_ok (P : C.Ok) {L H : Nat → UInt64} {b e : Nat} (hb : C.L.test b = true) (hbe : b < e) (he : e ≤ C.n) (hel : e < C.n → C.L.test e = true)
    (hw : ∀ q, b ≤ q → q < C.n → (L q, H q) = C.S q) : SlotsOk L H b e := by
  have w1 : ∀ q, b ≤ q → q < C.n → L q = (C.S q).1 := fun q h1 h2 => congrArg Prod.fst (hw q h1 h2)
  have w2 : ∀ q, b ≤ q → q < C.n → H q = (C.S q).2 := fun q h1 h2 => congrArg Prod.snd (hw q h1 h2)
  have six : ∀ q, q < C.n → IrOpView.byte0 (C.S q).1 = 6 → opcT C.T q = 0x18 := by
    intro q hq h
    by_cases h0 : opcT C.T q = 0
    · rw [S_zero P h0] at h; exact absurd h (by decide)
    obtain ⟨tag, sub, d, s, off, f⟩ := S_form P hq h0
    rw [f.word, IrOpView.byte0_packLo] at h
    exact f.wide.mp h
  refine ⟨fun q h1 h2 => by rw [w1 q h1 (by omega), w2 q h1 (by omega)]; exact word_ok P (by omega), fun q h1 h2 h3 => ?_, fun q h1 h2 h3 => ?_, fun q h1 h2 h3 => ?_⟩
  · rw [w1 q h1 (by omega)] at h3 ⊢
    by_cases h0 : opcT C.T q = 0
    · rw [S_zero P h0] at h3; exact absurd h3 (by decide)
    obtain ⟨tag, sub, d, s, off, f⟩ := S_form P (by omega) h0
    rw [f.word, IrOpView.byte0_packLo] at h3
    rw [f.word, IrOpView.byte3_packLo]; exact f.imm3 h3
  · rw [w1 q h1 (by omega)] at h3
    obtain ⟨a1, a2⟩ := (P.fine q (by omega)).wide (six q (by omega) h3)
    have : q + 1 ≠ e := fun h => P.leadOp e (by omega) (hel (by omega)) (h ▸ a2)
    refine ⟨by omega, ?_⟩
    rw [w1 (q + 1) (by omega) a1, S_zero P a2]
  · rw [w1 q h1 (by omega)] at h3
    have h0 : opcT C.T q = 0 := by
      apply Classical.byContradiction
      intro h0
      obtain ⟨tag, sub, d, s, off, f⟩ := S_form P (by omega) h0
      rw [f.word, IrOpView.byte0_packLo] at h3
      exact f.ne0 h3
    obtain ⟨a1, a2⟩ := (P.fine q (by omega)).half h0
    have hbq : b ≠ q := fun h => P.leadOp b (by omega) hb (h ▸ h0)
    refine ⟨by omega, ?_⟩
    rw [w1 (q - 1) (by omega) (by omega)]
    obtain ⟨tag, sub, d, s, off, f⟩ := S_form P (q := q - 1) (by omega) (by rw [a2]; decide)
    rw [f.word, IrOpView.byte0_packLo]; exact f.wide.mpr a2

end Ctx
end Trjitt.Ir.QuickFront.Fuse
