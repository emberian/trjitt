-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLifted

/-!
# No verified program comes back unoptimized

`run` returns its input where the sizes do not fit, where the first walk meets an operation that no frontend writes, or where a block would start inside an `lddw`. For a verified text of less than
2^23 slots that is entered at an operation, none of this happens. (Entered at the second half of an `lddw`, a program halts at its first step.)
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Backend.Reach (Strides HeadsWf)

/-- The walks behind the first are run on `p`, and their result is what `run` returns. -/
structure Taken (p : PackedIrProg) : Prop where
  fits  : p.numSlots < 2 ^ 27 ∧ fits p = true
  first : (starts p.slots p.cfg.textVaddr p.numSlots.toUInt32 0 0 (fresh (setSize p.numSlots.toUInt32) 0) (fresh (setSize p.numSlots.toUInt32) 8)).flags &&& 4 = 0
  made  : ∀ hn : p.numSlots.toUInt32.toNat < 2 ^ 27,
    let r := starts p.slots p.cfg.textVaddr p.numSlots.toUInt32 0 0 (fresh (setSize p.numSlots.toUInt32) 0) (fresh (setSize p.numSlots.toUInt32) 8)
    (tables p.numSlots.toUInt32 hn p.entryPc.toUInt32 p.slots .empty true r.bits (firstLead p true r)).H.size ≠ 0

/-- Where a branch goes that is itself an operation of the program. -/
theorem edge_on {p : PackedIrProg} (h : ∀ q < p.numSlots, PlainAt p q) (F : HeadsWf p) {a x : Nat} (ha : a < p.numSlots) (tg : tagNo (p.getSlot a) ≤ 27) (sa : Strides p 0 a)
    (k1 : (p.getSlot a).isBlockTerminator = true) (k2 : HasFlowEdge p a x) (hx : x < p.numSlots) : Strides p 0 x := by
  refine F.lands sa ha k1 ?_ hx
  unfold HasFlowEdge at k2
  generalize p.getSlot a = op at k1 k2 tg
  cases op <;> first | exact k2.elim | (simp [Trjitt.Backend.Reach.starts, Trjitt.Backend.Reach.successors, k2]; done) | exact absurd tg (by simp only [tagNo]; decide) | (cases k1; done) |
    (rcases k2 with k2 | k2 <;> simp [Trjitt.Backend.Reach.starts, Trjitt.Backend.Reach.successors, k2])

theorem lifted_taken {ver : Version} {cfg : AgaveConfig} {text : ByteArray} {e : Nat} {prog : VerifiedProgram} (hv : verifyProgramWithConfig ver text e cfg = .ok prog)
    (hs : text.size / 8 < 2 ^ 23) (he : (liftVerifiedProgramWithRaw prog text).getSlot prog.entryPc ≠ .empty) : Taken (liftVerifiedProgramWithRaw prog text) := by
  have hn : prog.numSlots = text.size / 8 := (verifyProgramWithConfig_raw_operandOk hv).2.2.1
  have w := verifyProgramWithConfig_liftWithRaw_wf ver text e cfg prog hv
  have T := verifyProgramWithConfig_textWf hv hs
  have F : HeadsWf (liftVerifiedProgramWithRaw prog text) := verifyProgramWithConfig_heads ver text e cfg prog hv he
  obtain ⟨ha, hp⟩ := own_spec (lift_own hv (by omega))
  have slot := liftVerifiedProgramWithRaw_getSlot prog text
  have bits : (liftVerifiedProgramWithRaw prog text).leaders.numBits = prog.numSlots ∧ (liftVerifiedProgramWithRaw prog text).leaders.bytes.size = (prog.numSlots + 7) / 8 := by
    refine ⟨?_, ?_⟩
    · show (liftSlotsLoop prog prog.numSlots 0 _ _).2.numBits = _
      have : ∀ rem i s (b : BitSet), (liftSlotsLoop prog rem i s b).2.numBits = b.numBits := by
        intro rem
        induction rem with
        | zero => intro _ _ _; rfl
        | succ r ih => intro i s b; dsimp only [liftSlotsLoop]; rw [ih]; split <;> first | rfl | (unfold BitSet.set; dsimp only; split <;> rfl)
      rw [this]; rfl
    · show (liftSlotsLoop prog prog.numSlots 0 _ _).2.bytes.size = _
      rw [(liftSlotsLoop_size prog _ _ _ _).2]; show (zeroByteArray _).size = _; rw [zeroByteArray_size]
  have ok := verifyProgramWithConfig_liftWithRaw_operandWf ver text e cfg prog hv
  have ne : (liftVerifiedProgramWithRaw prog text).entryPc = prog.entryPc := rfl
  have nn : (liftVerifiedProgramWithRaw prog text).numSlots = prog.numSlots := rfl
  generalize liftVerifiedProgramWithRaw prog text = p at *
  rw [← ne] at he
  have hlt : p.numSlots < 2 ^ 23 := by omega
  have tags : ∀ q < p.numSlots, tagNo (p.getSlot q) ≤ 18 := fun q hq => by
    rw [slot q (nn ▸ hq)]
    cases prog.insns[q]! with
    | none => decide
    | some i => cases i <;> (simp only [IrOpView.ofInsn, tagNo]; decide)
  have sz : Sized p := ⟨w.slotsSize, by omega, by have := w.entryLt; omega, w.entryLt⟩
  have pl : Plain 18 p := {
    toSized := sz
    at_ := hp
    tags := fun q hq => by
      rw [(hp q hq).tag, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]; exact UInt8.le_iff_toNat_le.mp (tags q hq)
    wide := fun q hq d v ho => by
      have a := ha q hq
      unfold DirectEntries.agrees at a
      rw [ho] at a
      split at a
      · rename_i x; cases x
      split at a
      · rename_i i hi
        have hi' := of_decide_eq_true a
        cases i <;> first | cases hi' | skip
        rename_i d' v'
        obtain ⟨er, her⟩ := decoded_lddw_next hi
        have lt : q + 1 < p.numSlots := by
          have k := ok q hq
          rw [ho] at k
          simp only [IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at k; omega
        refine ⟨lt, ?_⟩
        have b := ha (q + 1) lt
        unfold DirectEntries.agrees at b
        rw [her] at b
        split at b
        · rename_i x; exact eq_empty x
        · cases b
      · cases a }
  have on : ∀ x < p.numSlots, p.getSlot x ≠ .empty → Strides p 0 x := fun x hx h => strides_of_agrees ha x hx h
  have t27 : ∀ q < p.numSlots, tagNo (p.getSlot q) ≤ 27 := fun q hq => UInt8.le_trans (tags q hq) (by decide)
  obtain ⟨k1, k2⟩ := starts_takes p pl T.walk
  have p19 : Plain 19 p := { pl with tags := fun q hq => UInt32.le_trans (pl.tags q hq) (by decide) }
  obtain ⟨-, m2, m3, m4⟩ := starts_ok p sz hp (own_calls ha) k1
  refine ⟨⟨by omega, ?_⟩, k1, fun hn27 => ?_⟩
  · unfold fits
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    have := w.entryLt
    exact ⟨⟨⟨⟨⟨⟨by omega, w.slotsSize⟩, by omega⟩, bits.1.trans nn.symm⟩, by rw [bits.2, nn]⟩, w.entryLt⟩, w.entryLead⟩
  · intro r
    have hb : p.leaders.numBits = p.numSlots ∧ p.leaders.bytes.size = (p.numSlots + 7) / 8 := ⟨bits.1.trans nn.symm, by rw [bits.2, nn]⟩
    -- a walk from slot 0 meets operations only
    have walk : ∀ x < p.numSlots, Strides p 0 x → p.getSlot x ≠ .empty := fun x hx h => T.walk x hx h
    have after : ∀ a x, a + 1 = x → x < p.numSlots → (p.getSlot a).isBlockTerminator = true → Strides p 0 x := fun a x e hx t => by
      subst e
      have h := (on a (by omega) (fun e => by rw [e] at t; cases t)).snoc
      have : (p.getSlot a).slotStride = 1 := by
        have g := tags a (by omega)
        generalize p.getSlot a = op at t g
        cases op <;> first | rfl | (cases t; done) | exact absurd g (by simp only [tagNo]; decide)
      rwa [this] at h
    refine tables_taken p p19 hn27 (by omega) r.bits (firstLead p true r) .empty true (fun x hx hbit => walk x hx ?_) (walk 0 sz.pos (.refl _)) (firstLead_size p p19 hb w.entryLead true r m4 fun _ => ⟨ha, m3⟩).1 m2.size.2
    rcases hbit with hbit | hbit
    · rcases k2 x hx hbit with h | ⟨a, h, t⟩ | ⟨a, h, t, t'⟩
      · exact on x hx h
      · exact after a x h hx t
      · exact edge_on hp F h (t27 a h) (on a h fun e => by rw [e] at t; cases t) t t' hx
    · rcases firstLead_cases p p19 hb w.entryLead true r m4 (fun _ => ⟨ha, m3⟩) x hx hbit with h | ⟨-, rfl | rfl | h⟩
      · exact F.leader hx h
      · exact .refl _
      · exact F.entry hx
      · rcases m3.heads x hx h with h | ⟨a, h, t⟩ | ⟨a, h, t, t'⟩
        · exact on x hx h
        · refine after a x h hx ?_
          rcases t with t | t
          · generalize p.getSlot a = op at t; cases op <;> first | rfl | cases t
          · rw [t]; rfl
        · exact edge_on hp F h (t27 a h) (on a h fun e => by rw [e] at t; cases t) t t' hx

end Trjitt.Ir.FlatOptimizer

#trjitt_verify_axioms Trjitt.Ir.FlatOptimizer.lifted_taken
