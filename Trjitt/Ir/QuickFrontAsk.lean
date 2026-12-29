import Trjitt.Ir.QuickFrontGoes

/-! # `goesOn` reads the text and the finished slots -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n from Trjitt.Ir.FrameWindowScan

theorem text_or {T : ByteArray} {n : Nat} (hT : T.size = 8 * n) (hn : n < 2 ^ 25) {x : UInt32} {q : Nat} (hx : x.toNat = q) (hq : q < n) :
    opcOr T x = opcT T q ∧ regsOr T x = regsT T q ∧ offOr T x = offT T q := by
  subst hx
  have e := shl3 (pc := x) (by omega)
  have e1 : ((x ◁ 3) + 1).toNat = 8 * x.toNat + 1 := by rw [u32_add_toNat (by rw [e]; show 8 * x.toNat + 1 < _; omega), e]; rfl
  have e2 : ((x ◁ 3) + 2).toNat = 8 * x.toNat + 2 := by rw [u32_add_toNat (by rw [e]; show 8 * x.toNat + 2 < _; omega), e]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold opcOr; rw [byteAt_eq, e, ite_eq_left (by omega)]; rfl
  · unfold regsOr; rw [byteAt_eq, e1, ite_eq_left (by omega)]; rfl
  · unfold offOr; rw [e2]; rfl

/-- The base and the destination of a load behind the fold. -/
theorem load_regs {C : Ctx} (P : C.Ok) {q : Nat} (hq : q < C.n) (h0 : opcT C.T q ≠ 0) (k : kindE C.ver (opcT C.T q) = 0) {m : UInt64} {t : ByteArray} (hr : RelA m t (C.cur q)) :
    IrOpView.byte0 (C.S q).1 = 7 ∧ IrOpView.byte2 (C.S q).1 = regsT C.T q &&& 15 ∧
      IrOpView.byte3 (C.S q).1 = if Through m t (regsT C.T q ▷ 4) (offT C.T q) then 10 else regsT C.T q ▷ 4 := by
  have hd : (regsT C.T q &&& 15) < 10 := by
    rcases (P.fine q hq).dst with hd | hd | ⟨_, hd | hd | hd⟩
    · exact hd
    · exact absurd hd h0
    · rw [k] at hd; exact absurd hd (by decide)
    · rw [k] at hd; exact absurd hd (by decide)
    · rw [(kindOk C.ver _).k9.mpr hd.1] at k; exact absurd k (by decide)
  have h := (step_load (a := !C.hcr) (n := C.n) h0 (P.entryOk hq h0) k hr hd (P.src10 hq h0)).2.2
  have h : C.S q = _ := h
  rw [h]
  split
  · simp only [IrOpView.byte0_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo]; exact ⟨by trivial, by trivial, by trivial⟩
  · rw [slot_load h0 (P.entryOk hq h0) k]; simp only [IrOpView.byte0_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo]; exact ⟨by trivial, by trivial, by trivial⟩

theorem baseOf_eq {T t : ByteArray} {n : Nat} (hT : T.size = 8 * n) (hn : n < 2 ^ 25) {x : UInt32} {q : Nat} (hx : x.toNat = q) (hq : q < n) (m : UInt64) :
    baseOf t T m x = if Through m t (regsT T q ▷ 4) (offT T q) then 10 else regsT T q ▷ 4 := by
  obtain ⟨_, h2, h3⟩ := text_or hT hn hx hq
  unfold baseOf
  dsimp only
  rw [h2, h3]
  unfold Through
  by_cases h1 : regsT T q ▷ 4 < 10
  · by_cases hb : bit m (regsT T q ▷ 4).toUInt64 = true
    · simp [h1, hb]
    · simp [hb]
  · simp [h1]

/-- The tags of a slot by its kind. -/
theorem tag_kind {C : Ctx} (P : C.Ok) {q : Nat} (hq : q < C.n) (h0 : opcT C.T q ≠ 0) :
    ((kindE C.ver (opcT C.T q) != 0) = (IrOpView.byte0 (C.S q).1 != 7)) ∧ (ends (kindE C.ver (opcT C.T q)) && opcT C.T q != 0x05) = ce (IrOpView.byte0 (C.S q).1) := by
  obtain ⟨tag, sub, d, s, off, f⟩ := Ctx.S_form P hq h0
  rw [f.word, IrOpView.byte0_packLo]
  refine ⟨?_, f.ends'⟩
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Decidable.not_iff_not]
  constructor
  · intro k; rw [(f.acc (by rw [k]; decide)).1, k]; rfl
  · intro ht
    have hk : kindE C.ver (opcT C.T q) < 3 := Classical.byContradiction fun hk => f.other hk (by rw [ht]; decide)
    have h := (f.acc hk).1
    rw [ht] at h
    exact u8_all (P := fun k => k < 3 → 7 = k + 7 → k = 0) (by decide +kernel) _ hk h

theorem tagOf_eq {out : ByteArray} {n q : Nat} (hs : out.size = 16 * n) (hn : n < 2 ^ 25) (hq : q < n) {x : UInt32} (hx : x.toNat = q) :
    tagOf out x 0 = IrOpView.byte0 (loW out q) ∧ tagOf out x 2 = IrOpView.byte2 (loW out q) ∧ tagOf out x 3 = IrOpView.byte3 (loW out q) := by
  have e : (x ◁ 4).toNat = 16 * q := by rw [← hx]; exact u32_shl4_toNat (by omega)
  unfold tagOf
  refine ⟨(byte_lo hs hq).1 ?_, (byte_lo hs hq).2.1 ?_, (byte_lo hs hq).2.2 ?_⟩
  · rw [u32_add_toNat (by rw [e]; show 16 * q + 0 < _; omega), e]; rfl
  · rw [u32_add_toNat (by rw [e]; show 16 * q + 2 < _; omega), e]; rfl
  · rw [u32_add_toNat (by rw [e]; show 16 * q + 3 < _; omega), e]; rfl

/-- The copies behind a load, as the slot behind it sees them. -/
theorem rel_behind {C : Ctx} (P : C.Ok) {q : Nat} (hq : q + 1 < C.n) (h0 : opcT C.T q ≠ 0) (h1 : opcT C.T (q + 1) ≠ 0) (k : kindE C.ver (opcT C.T q) = 0) {m : UInt64} {t bar : ByteArray}
    (hr : RelA m t (C.cur q)) (hbar : ∀ q < C.n, bitAt bar q.toUInt32 = bitAt (if C.hcr then C.lead else C.barr) q.toUInt32) :
    RelA (if bitAt bar (q + 1).toUInt32 then 0 else kill m (regsT C.T q &&& 15).toUInt64) t (C.cur (q + 1)) := by
  have hd : (regsT C.T q &&& 15) < 10 := by
    rcases (P.fine q (by omega)).dst with hd | hd | ⟨_, hd | hd | hd⟩
    · exact hd
    · exact absurd hd h0
    · rw [k] at hd; exact absurd hd (by decide)
    · rw [k] at hd; exact absurd hd (by decide)
    · rw [(kindOk C.ver _).k9.mpr hd.1] at k; exact absurd k (by decide)
  have st := step_load (a := !C.hcr) (n := C.n) h0 (P.entryOk (by omega) h0) k hr hd (P.src10 (by omega) h0)
  have k1 : (stepAt C.ver C.cfg C.T C.n C.entry C.lead C.barr C.slots C.hcr q).2.1 = 1 := st.1
  have hc : C.cur (q + 1) = _ := cur_eq P C.hcr hq h1
  rw [hc, hbar _ hq]
  have env := env_next P C.hcr (by omega) h0 (by rw [k1]; decide)
  have hbar' : bitAt (if C.hcr then C.lead else C.barr) (q + 1).toUInt32 = true → C.L.test (q + 1) = true := by
    have e : (q + 1).toUInt32.toNat = q + 1 := toUInt32_toNat (by have := P.small; omega)
    intro h
    cases hh : C.hcr <;> rw [hh] at h
    · exact P.sub _ hq (by rw [← e]; rw [← bitAt_eq]; exact h)
    · have := (bitAt_eq C.n C.lead (q + 1).toUInt32).symm.trans h; rwa [e] at this
  by_cases h : bitAt (if C.hcr then C.lead else C.barr) (q + 1).toUInt32 = true
  · rw [ite_eq_left h, ite_eq_left ⟨hbar' h, h⟩]; exact rel_zero t
  · rw [ite_eq_right h, ite_eq_right (fun x => h x.2), env]; exact st.2.1

theorem go_next {tp tb tl a b : UInt8} {l2 : Bool} {d1 d2 tn : UInt8} {o3 l3 : Bool} {tf tn2 c d d0 d3 d' d3' : UInt8} (h : tn ≠ 7) :
    go tp tb tl a b l2 d1 d2 tn o3 l3 tf tn2 c d d0 d3 = go tp tb tl a b l2 d1 d2 tn o3 l3 tf tn2 c d' d0 d3' := by
  unfold go; simp only [show (tn != 7) = true from bne_iff_ne.mpr h, Bool.true_or, Bool.or_true, ↓reduceIte]

/-- What `goesOn` asks, by the finished slots in front and by main's words of the slots to come. -/
theorem ask_go {C : Ctx} (P : C.Ok) {out t bar : ByteArray} {pc : UInt32} {m : UInt64} (hsz : out.size = 16 * C.n) (hpc : pc.toNat < C.n) (h0 : opcT C.T pc.toNat ≠ 0)
    (hb : (table C.ver).size = 1024) (hr : RelA m t (C.cur pc.toNat))
    (hbar : ∀ q < C.n, bitAt bar q.toUInt32 = bitAt (if C.hcr then C.lead else C.barr) q.toUInt32) :
    goesOn C.T (table C.ver) hb C.lead bar t out C.n.toUInt32 pc m = if pc.toNat < 2 ∨ C.n < pc.toNat + 2 then false else
      go (IrOpView.byte0 (C.S pc.toNat).1) (IrOpView.byte0 (loW out (pc.toNat - 1))) (IrOpView.byte0 (loW out (pc.toNat - 2))) (IrOpView.byte3 (loW out (pc.toNat - 2)))
        (IrOpView.byte3 (C.S pc.toNat).1) (C.L.test (pc.toNat - 2)) (IrOpView.byte2 (loW out (pc.toNat - 2))) (IrOpView.byte2 (C.S pc.toNat).1) (IrOpView.byte0 (C.S (pc.toNat + 1)).1)
        (decide (pc.toNat < 3 ∨ C.n < pc.toNat + 3)) (C.L.test (pc.toNat - 3)) (IrOpView.byte0 (loW out (pc.toNat - 3))) (IrOpView.byte0 (C.S (pc.toNat + 2)).1)
        (IrOpView.byte3 (loW out (pc.toNat - 3))) (IrOpView.byte3 (C.S (pc.toNat + 1)).1) (IrOpView.byte2 (loW out (pc.toNat - 3))) (IrOpView.byte2 (C.S (pc.toNat + 1)).1) := by
  have hn := P.small
  have hN : C.n.toUInt32.toNat = C.n := toUInt32_toNat (by omega)
  have lt2 : (decide (pc < 2)) = decide (pc.toNat < 2) := decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  have lt3 : (decide (pc < 3)) = decide (pc.toNat < 3) := decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  have p1 : (pc + 1).toNat = pc.toNat + 1 := add_nat (k := 1) (by decide) (by omega)
  have p2 : (pc + 2).toNat = pc.toNat + 2 := add_nat (k := 2) (by decide) (by omega)
  have p3 : (pc + 3).toNat = pc.toNat + 3 := add_nat (k := 3) (by decide) (by omega)
  have gt2 : (decide (pc + 2 > C.n.toUInt32)) = decide (C.n < pc.toNat + 2) := decide_eq_decide.mpr (by show C.n.toUInt32 < pc + 2 ↔ _; rw [UInt32.lt_iff_toNat_lt, hN, p2])
  have gt3 : (decide (pc + 3 > C.n.toUInt32)) = decide (C.n < pc.toNat + 3) := decide_eq_decide.mpr (by show C.n.toUInt32 < pc + 3 ↔ _; rw [UInt32.lt_iff_toNat_lt, hN, p3])
  have K : ∀ o, kindOf (table C.ver) hb o = kindE C.ver o := fun o => (table_read C.ver hb o).1
  unfold goesOn
  rw [lt2, lt3, gt2, gt3]
  by_cases hr2 : pc.toNat < 2 ∨ C.n < pc.toNat + 2
  · rw [ite_eq_left hr2, ite_eq_left]
    rcases hr2 with h | h <;> rw [decide_eq_true h] <;> simp
  rw [ite_eq_right hr2, decide_eq_false (by omega : ¬ pc.toNat < 2), decide_eq_false (by omega : ¬ C.n < pc.toNat + 2)]
  obtain ⟨o0, r0, _⟩ := text_or P.size hn (x := pc) rfl hpc
  obtain ⟨o1, r1, _⟩ := text_or P.size hn p1 (by omega)
  obtain ⟨g1, g2⟩ := tag_kind P hpc h0
  have hl2 : bitAt C.lead (pc - 2) = C.L.test (pc.toNat - 2) := by
    rw [bitAt_eq C.n, show (pc - 2).toNat = _ from sub_nat (k := 2) (by decide) (by omega)]
  obtain ⟨y1, _, _⟩ := tagOf_eq hsz hn (q := pc.toNat - 1) (by omega) (x := pc - 1) (sub_nat (k := 1) (by decide) (by omega))
  obtain ⟨y2, y3, y4⟩ := tagOf_eq hsz hn (q := pc.toNat - 2) (by omega) (x := pc - 2) (sub_nat (k := 2) (by decide) (by omega))
  simp only [K, o0, r0, o1, r1, g1, hl2, y1, y2, y3, y4]
  unfold go
  by_cases hk : kindE C.ver (opcT C.T pc.toNat) = 0
  · obtain ⟨l1, l2, l3⟩ := load_regs P hpc h0 hk hr
    have hw : opcT C.T (pc.toNat + 1) ≠ 0 := fun h => by
      have := ((P.fine (pc.toNat + 1) (by omega)).half h).2
      rw [Nat.add_sub_cancel] at this
      rw [(kindOk C.ver _).k14.mpr this] at hk; exact absurd hk (by decide)
    obtain ⟨n1, n2⟩ := tag_kind P (q := pc.toNat + 1) (by omega) hw
    rw [baseOf_eq P.size hn (x := pc) rfl hpc, ← l3, ← l2]
    simp only [n1, n2]
    by_cases h3 : pc.toNat < 3 ∨ C.n < pc.toNat + 3
    · have e : (decide (pc.toNat < 3) || decide (C.n < pc.toNat + 3)) = true := by rcases h3 with h | h <;> rw [decide_eq_true h] <;> simp
      rw [e, decide_eq_true h3]
      simp only [Bool.false_or, Bool.true_or, ↓reduceIte]
      rfl
    · have hl3 : bitAt C.lead (pc - 3) = C.L.test (pc.toNat - 3) := by
        rw [bitAt_eq C.n, show (pc - 3).toNat = _ from sub_nat (k := 3) (by decide) (by omega)]
      obtain ⟨z1, z2, z3⟩ := tagOf_eq hsz hn (q := pc.toNat - 3) (by omega) (x := pc - 3) (sub_nat (k := 3) (by decide) (by omega))
      obtain ⟨o2, _, _⟩ := text_or P.size hn p2 (by omega)
      rw [decide_eq_false h3, decide_eq_false (by omega : ¬ pc.toNat < 3), decide_eq_false (by omega : ¬ C.n < pc.toNat + 3), hl3, z1, z2, z3, o2]
      by_cases hk1 : kindE C.ver (opcT C.T (pc.toNat + 1)) = 0
      · have hw2 : opcT C.T (pc.toNat + 2) ≠ 0 := fun h => by
          have := ((P.fine (pc.toNat + 2) (by omega)).half h).2
          rw [show pc.toNat + 2 - 1 = pc.toNat + 1 by omega] at this
          rw [(kindOk C.ver _).k14.mpr this] at hk1; exact absurd hk1 (by decide)
        have e1 : pc + 1 = (pc.toNat + 1).toUInt32 := UInt32.toNat_inj.mp (by rw [p1, toUInt32_toNat (by omega)])
        have rb := rel_behind P (by omega) h0 hw hk hr hbar
        obtain ⟨_, m2, m3⟩ := load_regs P (q := pc.toNat + 1) (by omega) hw hk1 rb
        rw [(tag_kind P (q := pc.toNat + 2) (by omega) hw2).2, l2, baseOf_eq P.size hn (x := pc + 1) p1 (by omega), e1, ← m3, ← m2]
        simp only [Bool.false_or, Bool.or_false]
        rfl
      · have e : (IrOpView.byte0 (C.S (pc.toNat + 1)).1 != 7) = true := by rw [← n1]; exact bne_iff_ne.mpr hk1
        rw [e]
        simp only [Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte]
        rfl
  · have e : (IrOpView.byte0 (C.S pc.toNat).1 != 7) = true := by rw [← g1]; exact bne_iff_ne.mpr hk
    rw [e]
    simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true]

end Trjitt.Ir.QuickFront.Fuse
