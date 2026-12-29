import Trjitt.Ir.QuickFrontWindows
import Trjitt.Ir.QuickFrontEnv

/-! # From group to group in main's lowering -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FusedPipeline

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.rd Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.lowerLoop Trjitt.Ir.FusedPipeline.Walk.n Trjitt.Ir.FusedPipeline.Walk.r10Win
  Trjitt.Ir.FusedPipeline.Walk.src Trjitt.Ir.FusedPipeline.Walk.count Trjitt.Ir.FusedPipeline.Walk.stop Trjitt.Ir.FusedPipeline.lowerFrom
  Trjitt.Ir.FusedPipeline.FusedFrameWinAcc.of Trjitt.Ir.FusedPipeline.BlockSource.stop Trjitt.Ir.FusedPipeline.BlockSource.start Trjitt.Ir.FusedPipeline.BlockSource.next from Trjitt.Ir.FrameWindowScan

theorem shr_zero {x : UInt8} {k : Nat} (hk : k < 8) (h : x >>> k.toUInt8 = 0) : ∀ j, k ≤ j → j < 8 → x.toNat.testBit j = false := by
  have : ∀ k : Fin 8, ∀ x : UInt8, x >>> k.val.toUInt8 = 0 → ∀ j : Fin 8, k.val ≤ j.val → x.toNat.testBit j.val = false := by
    intro k x
    exact u8_all (P := fun x => ∀ k : Fin 8, x >>> k.val.toUInt8 = 0 → ∀ j : Fin 8, k.val ≤ j.val → x.toNat.testBit j.val = false) (by decide +kernel) x k
  exact fun j h1 h2 => this ⟨k, hk⟩ x h ⟨j, h2⟩ h1

theorem nextGroup_eq (leaders : BitSet) (slots : ByteArray) (n pc : UInt32) (hn : n.toNat < 2 ^ 27) (h : pc < n) :
    nextGroup leaders slots n pc hn = if (QuickFront.byteAt leaders.bytes (pc >>> 3) >>> (pc &&& 7).toUInt8 == 0) = true then nextGroup leaders slots n (pc + (8 - (pc &&& 7))) hn
      else if ((QuickFront.byteAt leaders.bytes (pc >>> 3) >>> (pc &&& 7).toUInt8) &&& 1 == 1 && !quickLoadContinuation leaders slots pc) = true then pc
      else nextGroup leaders slots n (pc + 1) hn := by
  rw [nextGroup, dite_eq_left h]; rfl

theorem nextGroup_spec (leaders : BitSet) (slots : ByteArray) (n : UInt32) (hn : n.toNat < 2 ^ 27) : ∀ k, ∀ pc : UInt32, n.toNat - pc.toNat = k → pc.toNat ≤ n.toNat →
    pc.toNat ≤ (nextGroup leaders slots n pc hn).toNat ∧ (nextGroup leaders slots n pc hn).toNat ≤ n.toNat ∧
    (nextGroup leaders slots n pc hn < n → leaders.test (nextGroup leaders slots n pc hn).toNat = true ∧ quickLoadContinuation leaders slots (nextGroup leaders slots n pc hn) = false) ∧
    ∀ c : UInt32, pc.toNat ≤ c.toNat → c < nextGroup leaders slots n pc hn → leaders.test c.toNat = true → quickLoadContinuation leaders slots c = true := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro pc hk hpc
    by_cases h : pc < n
    · rw [nextGroup_eq leaders slots n pc hn h]
      have hlt := UInt32.lt_iff_toNat_lt.mp h
      have p1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
      have h7 := u32_and7 pc
      have h3 := u32_shr3 pc
      have hb : ∀ x, x = QuickFront.byteAt leaders.bytes (pc >>> 3) >>> (pc &&& 7).toUInt8 → (x = 0 → ∀ c, pc.toNat ≤ c → c < pc.toNat + (8 - pc.toNat % 8) → leaders.test c = false) ∧
          ((x &&& 1 == 1) = leaders.test pc.toNat) := by
        intro x hx
        have hx1 : (x &&& 1 == 1) = leaders.test pc.toNat := by
          rw [← bitAt_eq leaders.numBits leaders.bytes pc, hx, ← bne0]; rfl
        refine ⟨fun h0 c h1 h2 => ?_, hx1⟩
        rw [byteAt_eq, h3] at hx
        by_cases hs : pc.toNat / 8 < leaders.bytes.size
        · rw [ite_eq_left hs] at hx
          have : (⟨leaders.numBits, leaders.bytes⟩ : BitSet).test c = _ := test_bit leaders.numBits leaders.bytes c (by omega)
          rw [show (⟨leaders.numBits, leaders.bytes⟩ : BitSet) = leaders from rfl] at this
          rw [this, show c / 8 = pc.toNat / 8 by omega]
          have e : (pc &&& 7).toUInt8 = (pc.toNat % 8).toUInt8 := UInt8.toNat_inj.mp (by rw [UInt32.toNat_toUInt8, h7]; exact (UInt8.toNat_ofNat').symm)
          rw [e] at hx
          exact shr_zero (by omega) (hx.symm.trans h0) _ (by omega) (by omega)
        · unfold BitSet.test; dsimp only; rw [ite_eq_right (by omega)]
      obtain ⟨hz, h1⟩ := hb _ rfl
      generalize QuickFront.byteAt leaders.bytes (pc >>> 3) >>> (pc &&& 7).toUInt8 = x at hz h1 ⊢
      by_cases hx : x = 0
      · rw [ite_eq_left (beq_iff_eq.mpr hx)]
        have p8 : (pc + (8 - (pc &&& 7))).toNat = pc.toNat + (8 - pc.toNat % 8) := by
          have : (8 - (pc &&& 7)).toNat = 8 - pc.toNat % 8 := by
            rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h7]; show _ ≤ 8; omega)), h7]; rfl
          rw [u32_add_toNat (by omega), this]
        by_cases hin : pc.toNat + (8 - pc.toNat % 8) ≤ n.toNat
        · obtain ⟨a1, a2, a3, a4⟩ := ih _ (by omega) (pc + (8 - (pc &&& 7))) rfl (by rw [p8]; exact hin)
          rw [p8] at a1 a4
          refine ⟨by omega, a2, a3, fun c h1 h2 h3 => ?_⟩
          by_cases hc : pc.toNat + (8 - pc.toNat % 8) ≤ c.toNat
          · exact a4 c hc h2 h3
          · rw [hz hx c.toNat h1 (by omega)] at h3; cases h3
        · have e : nextGroup leaders slots n (pc + (8 - (pc &&& 7))) hn = n := by
            rw [nextGroup, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]
          rw [e]
          refine ⟨hpc, Nat.le_refl _, fun h => absurd h (UInt32.lt_irrefl _), fun c h1 h2 h3 => ?_⟩
          have := UInt32.lt_iff_toNat_lt.mp h2
          rw [hz hx c.toNat h1 (by omega)] at h3; cases h3
      · rw [ite_eq_right (fun h => hx (beq_iff_eq.mp h)), h1]
        by_cases hc : (leaders.test pc.toNat && !quickLoadContinuation leaders slots pc) = true
        · rw [ite_eq_left hc]
          rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact ⟨Nat.le_refl _, hpc, fun _ => hc, fun c h1 h2 => by have := UInt32.lt_iff_toNat_lt.mp h2; omega⟩
        · rw [ite_eq_right hc]
          obtain ⟨a1, a2, a3, a4⟩ := ih _ (by omega) (pc + 1) rfl (by omega)
          rw [p1] at a1 a4
          refine ⟨by omega, a2, a3, fun c h1 h2 hct => ?_⟩
          by_cases he : c = pc
          · subst he
            rw [hct] at hc; simpa using hc
          · exact a4 c (by have : c.toNat ≠ pc.toNat := fun h => he (UInt32.toNat_inj.mp h); omega) h2 hct
    · rw [nextGroup, dite_eq_right h]
      have : pc.toNat = n.toNat := by have := mt UInt32.lt_iff_toNat_lt.mpr h; omega
      exact ⟨hpc, Nat.le_refl _, fun h => absurd h (UInt32.lt_irrefl _), fun c h1 h2 => by have := UInt32.lt_iff_toNat_lt.mp h2; omega⟩

section
variable {p : PackedIrProg} {mprot : BitSet}

/-- Main's lowering, at the start of group `b` over the slab `s`, ends in `R`. -/
def At (W : Walk p mprot) (R : Lowered p mprot) (b : UInt32) (s : Lowered p mprot) : Prop :=
  ∃ (e0 : UInt32) (he0 : e0 ≤ Walk.n W) (t : ByteArray), TabOk t ∧ lowerLoop W b e0 e0 he0 0 t s = R

theorem clean {t : ByteArray} (h : TabOk t) : (rd t 4 != 0) = false := by
  have : rd t 4 = 0 := h.2.1
  rw [this]; rfl

/-- The end of a group with nothing in the table. -/
theorem to_next (W : Walk p mprot) (b e : UInt32) (he : e ≤ Walk.n W) {t : ByteArray} (ht : TabOk t) (s : Lowered p mprot) :
    lowerLoop W b e e he 0 t s = if b < Walk.count W then
      (if b < next (Walk.src W) b (Walk.stop W s.1 b).1 then
        lowerLoop W (next (Walk.src W) b (Walk.stop W s.1 b).1) (Walk.stop W s.1 b).1 (start (Walk.src W) b) (Walk.stop W s.1 b).2 0 t s else s) else s := by
  rw [lowerLoop, dite_eq_right (UInt32.lt_irrefl _)]
  simp only [clean ht, Bool.false_eq_true, ↓reduceIte, dite_eq_ite]

theorem at_end {W : Walk p mprot} {R s : Lowered p mprot} {b : UInt32} (h : At W R b s) (hb : ¬ b < Walk.count W) : R = s := by
  obtain ⟨e0, he0, t, ht, h⟩ := h
  rw [to_next W b e0 he0 ht, ite_eq_right hb] at h
  exact h.symm

theorem at_step {W : Walk p mprot} {R s : Lowered p mprot} {b : UInt32} {L : BitSet} (hsrc : Walk.src W = .leaders L) (hcount : Walk.count W = Walk.n W) (hn : (Walk.n W).toNat ≤ 2 ^ 25)
    (hmp : mprot = BitSet.empty 0) (h : At W R b s) (hb : b < Walk.n W) {e : UInt32} (he : nextGroup L s.1 (Walk.n W) (b + 1) (by omega) = e) (hbe : b < e) (hen : e ≤ Walk.n W)
    (ok : SlotsOk (loW s.1) (hiW s.1) b.toNat e.toNat) :
    ∃ s', At W R e s' ∧ s'.1.size = s.1.size ∧ ∀ q, hiW s'.1 q = hiW s.1 q ∧
      loW s'.1 q = if b.toNat ≤ q ∧ q < e.toNat then grouped (Walk.r10Win W) (fun k => fr p.version p.cfg (loW s.1 k)) b.toNat e.toNat q else loW s.1 q := by
  obtain ⟨e0, he0, t, ht, h⟩ := h
  have hstop : (Walk.stop W s.1 b).1 = e := by
    unfold Walk.stop
    rw [hsrc]
    show (if h : nextGroup L s.1 (Walk.n W) (b + 1) (by omega) ≤ Walk.n W then (⟨_, h⟩ : {e : UInt32 // e ≤ Walk.n W}) else ⟨Walk.n W, _⟩).1 = e
    rw [dite_eq_left (by rw [he]; exact hen)]; exact he
  have hnext : next (Walk.src W) b (Walk.stop W s.1 b).1 = e := by rw [hsrc]; exact hstop
  have hstart : start (Walk.src W) b = b := by rw [hsrc]; rfl
  rw [to_next W b e0 he0 ht, ite_eq_left (by rw [hcount]; exact hb), hnext, ite_eq_left hbe, hstart] at h
  obtain ⟨t', s', ht', eq, hsz, hw⟩ := lower_group W hmp hn (nb := e) hen hbe ht s ok
  have move : ∀ (x : {e' : UInt32 // e' ≤ Walk.n W}), x.1 = e → lowerLoop W e x.1 b x.2 0 t s = lowerLoop W e e b hen 0 t s := by rintro ⟨x, hx⟩ rfl; rfl
  rw [move _ hstop, eq] at h
  exact ⟨s', ⟨e, hen, t', ht', h⟩, hsz, hw⟩

/-- Main's lowering of a whole program by leaders. -/
theorem lower_start (p : PackedIrProg) (hsz : p.slots.size = 16 * p.numSlots) (h : p.numSlots < 2 ^ 27) :
    ∃ (W : Walk p (BitSet.empty 0)) (R : Lowered p (BitSet.empty 0)), (Walk.n W).toNat = p.numSlots ∧ Walk.r10Win W = !p.cfg.enableStackFrameGaps ∧ Walk.src W = .leaders p.leaders ∧
      Walk.count W = Walk.n W ∧ (lowerLeaderBlocks p (BitSet.empty 0) hsz).prog = { p with slots := R.1 } ∧
      ∀ hn, At W R (nextGroup p.leaders p.slots (Walk.n W) 0 hn) ⟨p.slots, LowerInv.refl p _⟩ := by
  unfold lowerLeaderBlocks
  rw [dite_eq_left h]
  cases p
  unfold lowerFrom
  dsimp only
  exact ⟨_, _, toUInt32_toNat h, rfl, rfl, rfl, rfl, fun _ => ⟨0, UInt32.zero_le, .empty, TabOk.empty, rfl⟩⟩

end
end Trjitt.Ir.QuickFront.Fuse
