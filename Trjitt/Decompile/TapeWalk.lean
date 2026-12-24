-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeWalkDerive

/-!
# The walk over the code of paths

`walk_sound`: a run that ends well has given up, or it ends as one of the paths the walk found: with the path's number in `r0`, the
facts of the path hold, and the frame has what the walk says.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

section
variable {G : Ground} {Ps : Array Prog} {Q : VerifiedProgram} {D : Dag} {C : PathCode} {M : Mem} {T : Nat → UInt64} {sys : SyscallHandler} {σ σ' : SSt} {s : VmState}

/-- The frame of a run that has ended. -/
def Left (G : Ground) (M : Mem) (T : Nat → UInt64) (σ : SSt) (S : Mem) : Prop := ∀ j x, σ.word j = some x → j < 512 ∧ readM S (G.base + 8 * j) .b8 = x.eval M T

theorem far_offset {x : Sx} {off : Int16} (h : x.sum ≠ (none, 0)) : x.eval M T + offU off = (match x.sum.1 with | some k => T k | none => 0) + (x.sum.2 + offU off) := by
  rw [sum_eval h, UInt64.add_assoc]; rfl

theorem small_imm {n : Nat} (h : n < 1000) : sext32To64 (Int32.ofNat (n + 1)) = (n + 1).toUInt64 := by
  have key : ∀ k : Fin 1001, sext32To64 (Int32.ofNat k.val) = k.val.toUInt64 := by decide +kernel
  exact key ⟨n + 1, by omega⟩

/-- Outside of the stack the memory is what it was. -/
theorem load_far {cfg : AgaveConfig} (h : Holds G M T σ s) (hg : cfg.enableStackFrameGaps = false) {w : MemWidth} {a : UInt64} (ha : accountsAt ≤ a) (hz : G.m0.stack.vaddr = 0x200000000 ∧ G.m0.stack.data.size = stackLen) :
    G.m0.loadWithCfg cfg w a = s.mem.loadWithCfg cfg w a := by
  have hl : stackLen = 262144 := by unfold stackLen; rfl
  have none_ : ∀ r : MemRegion, r.vaddr = 0x200000000 → r.data.size = stackLen → r.offsetOf a w.bytes = none := fun r h1 h2 => by
    unfold MemRegion.offsetOf
    rw [h1, h2, hl]
    have h3 := UInt64.le_iff_toNat_le.mp ha
    have e1 : accountsAt.toNat = 0x400000000 := rfl
    have e2 : (0x200000000 : UInt64).toNat = 0x200000000 := rfl
    have h4 : (0x200000000 : UInt64) ≤ a := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [ite_eq_left h4]
    dsimp only
    rw [ite_eq_right (by rw [UInt64.toNat_sub_of_le _ _ h4]; omega)]
  have n1 := none_ _ hz.1 hz.2
  have n2 := none_ _ h.sane.base h.sane.size
  have hr := h.rest
  have key : ∀ m : GuestMem, m.stack.offsetOf a w.bytes = none → m.loadWithCfg cfg w a = ({ m with stack := G.m0.stack } : GuestMem).loadWithCfg cfg w a := fun m hm => by
    unfold GuestMem.loadWithCfg GuestMem.load
    simp only [hg, Bool.not_false, ite_true, hm, n1]
  rw [key s.mem n2, hr]

/-- The piece asks the runtime for an address. -/
def Act.derives : Act → Bool
  | .derive .. => true
  | _ => false

/-- The code asks the runtime for an address somewhere. Code that does not makes no system call at all. -/
def Acts.derives : Acts → Bool
  | .stop _ => false
  | .seq a k => a.derives || k.derives
  | .fork _ _ a b => a.derives || b.derives

/-- **One piece.** -/
theorem actStep_sound (hS : Sound Ps Q C G) {a : Act} (hD : a.derives = true → Derives sys) (hV : Values Ps D M T) (hW : Mapped Q.cfg (world Ps M) G.m0) (h : Holds G M T σ s) {fs fs' : List Fact} (hf : ∀ f ∈ fs, f.Holds Ps D T) {pc' : Nat}
    (hc : actStep Ps Q D C s.pc σ fs a = some (pc', σ', fs')) {m : Nat} {sF : VmState} (he : Ends Q sys m s sF) :
    sF.getReg 0 = 0 ∨ ∃ m' t, m' ≤ m ∧ Ends Q sys m' t sF ∧ t.pc = pc' ∧ Holds G M T σ' t ∧ ∀ f ∈ fs', f.Holds Ps D T := by
  obtain ⟨hb, hb2⟩ := hS.base
  cases a with
  | step =>
    simp only [actStep] at hc
    split at hc
    · rename_i i hi
      rw [Option.map_eq_some_iff] at hc
      obtain ⟨τ, hτ, e⟩ := hc
      cases e
      rw [hb] at hτ
      obtain ⟨m', t, rfl, ⟨g1, g2⟩, e1⟩ := he.goes (sstep_sound hS.ver hS.gap h hi hτ)
      exact .inr ⟨m', t, by omega, e1, g2, g1, hf⟩
    · cases hc
  | bind r i =>
    simp only [actStep] at hc
    split at hc
    · rename_i x hx
      split at hc
      · rename_i hh
        obtain ⟨h1, h2, h3, h4⟩ := hh
        cases hc
        refine .inr ⟨m, s, Nat.le_refl _, he, rfl, h.rename h2 fun y hy => ?_, hf⟩
        cases hy
        rw [h.regs r x hx]
        show _ = T (D.nc + i)
        rw [hV.node i h1]
        exact isNd_sound hV (fun k j hj => by rw [hj] at h4; exact hf _ (by simpa [wasCalled] using h4)) h3
      · cases hc
    · cases hc
  | test f =>
    simp only [actStep] at hc
    split at hc
    · rename_i q hq
      split at hc
      · rename_i c x y to hj
        split at hc
        · rename_i hh
          obtain ⟨rfl, ht⟩ := hh
          cases hc
          obtain ⟨m', t, rfl, ⟨g1, g2⟩, e1⟩ := he.goes (jump_goes h hq hj)
          cases hv : evalJcc64 c (x.eval M T) (y.eval M T) with
          | true => rw [hv, ite_eq_left rfl] at g2; exact .inl (gave_up hS g1.sane g2 g1.frames e1)
          | false =>
            rw [hv, ite_eq_right (by decide)] at g2
            exact .inr ⟨m', t, by omega, e1, g2, g1, fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg
              · exact tests_sound hV ht hv
              · exact hf g hg⟩
        · cases hc
      · cases hc
    · cases hc
  | far i =>
    simp only [actStep] at hc
    split at hc
    · rename_i w d r off hi
      split at hc
      · rename_i x hx
        split at hc
        · rename_i hh
          obtain ⟨h1, h2, h3, h4⟩ := hh
          cases hc
          obtain ⟨g1, g2⟩ := farOk_sound hV hf hW h1 h3
          obtain ⟨m', t, rfl, ⟨v, hv, rfl⟩, e1⟩ := he.goes (goes_ldx (P := fun t => ∃ v, s.mem.loadWithCfg Q.cfg w (s.getReg r + offU off) = some v ∧ t = wrote s d v (s.pc + 1)) hi fun v hv => ⟨v, hv, rfl⟩)
          refine .inr ⟨m', _, by omega, e1, rfl, h.put h2 ?_, hf⟩
          show v = T (D.nc + i)
          rw [h.regs r x hx, far_offset h4] at hv
          exact g2 v (by rw [load_far h hS.gap g1 hS.m0]; exact hv)
        · cases hc
      · cases hc
    · cases hc
  | call i n r st rs =>
    simp only [actStep] at hc
    rw [Option.map_eq_some_iff] at hc
    obtain ⟨τ, hτ, e⟩ := hc
    cases e
    rcases callStep_sound hS hV h hτ he with g | ⟨m', t, g1, g2, g3, g4, g5⟩
    · exact .inl g
    · exact .inr ⟨m', t, by omega, g2, g3, g4, fun f hf' => by
        rcases List.mem_cons.mp hf' with rfl | hf'
        · exact g5
        · exact hf f hf'⟩
  | derive i sw tw ow bw rs =>
    simp only [actStep] at hc
    rw [Option.map_eq_some_iff] at hc
    obtain ⟨τ, hτ, e⟩ := hc
    cases e
    rcases deriveStep_sound hS (hD rfl) hV h hτ he with g | ⟨m', t, g1, g2, g3, g4, g5⟩
    · exact .inl g
    · exact .inr ⟨m', t, by omega, g2, g3, g4, fun f hf' => by
        rcases List.mem_cons.mp hf' with rfl | hf'
        · exact g5
        · exact hf f hf'⟩

/-- **What the walk shows.** -/
theorem walk_sound (hS : Sound Ps Q C G) (hV : Values Ps D M T) (hW : Mapped Q.cfg (world Ps M) G.m0) : ∀ (as : Acts) (_ : as.derives = true → Derives sys) (pc : Nat) (σ : SSt) (fs : List Fact) (l : List End),
    walk Ps Q D C as pc σ fs = some l → ∀ (m : Nat) (s sF : VmState), s.pc = pc → Holds G M T σ s → (∀ f ∈ fs, f.Holds Ps D T) → Ends Q sys m s sF →
      sF.getReg 0 = 0 ∨ ∃ e ∈ l, sF.getReg 0 = (e.1 + 1).toUInt64 ∧ Left G M T e.2.1 (stk sF) ∧ ∀ f ∈ e.2.2, f.Holds Ps D T := by
  intro as
  induction as with
  | stop n =>
    intro _ pc σ fs l hw m s sF hpc h hf he
    simp only [walk] at hw
    split at hw
    · rename_i hh
      cases hw
      obtain ⟨g1, g2⟩ := ends_with hS hh.2 h.sane hpc h.frames he
      refine .inr ⟨_, List.mem_singleton.mpr rfl, by rw [g1]; exact small_imm hh.1, fun j x hx => by rw [g2]; exact h.frame j x hx, hf⟩
    · cases hw
  | seq a k ih =>
    intro hD pc σ fs l hw m s sF hpc h hf he
    subst hpc
    simp only [walk] at hw
    split at hw
    · rename_i pc' σ' fs' ha
      rcases actStep_sound hS (fun e => hD (by simp [Acts.derives, e])) hV hW h hf ha he with g | ⟨m', t, -, g2, g3, g4, g5⟩
      · exact .inl g
      · exact ih (fun e => hD (by simp [Acts.derives, e])) _ _ _ _ hw m' t sF g3 g4 g5 g2
    · cases hw
  | fork a pol go jump ih1 ih2 =>
    intro hD pc σ fs l hw m s sF hpc h hf he
    subst hpc
    simp only [walk] at hw
    split at hw
    · rename_i q hq
      split at hw
      · rename_i c x y to hj
        split at hw
        · rename_i ht
          split at hw
          · rename_i l1 l2 w1 w2
            cases hw
            obtain ⟨m', t, rfl, ⟨g1, g2⟩, e1⟩ := he.goes (jump_goes h hq hj)
            cases hv : evalJcc64 c (x.eval M T) (y.eval M T) with
            | true =>
              rw [hv, ite_eq_left rfl] at g2
              have hc := testsCond_sound hV ht hv
              rcases ih2 (fun e => hD (by simp [Acts.derives, e])) _ _ _ _ w2 m' t sF g2 g1 (fun f hf' => by
                rcases List.mem_cons.mp hf' with rfl | hf'
                · show (T a != 0) = !pol; rw [hc]; cases pol <;> rfl
                · exact hf f hf') e1 with r | ⟨e, r1, r2⟩
              · exact .inl r
              · exact .inr ⟨e, List.mem_append.mpr (.inr r1), r2⟩
            | false =>
              rw [hv, ite_eq_right (by decide)] at g2
              have hc := testsCond_sound hV ht hv
              rcases ih1 (fun e => hD (by simp [Acts.derives, e])) _ _ _ _ w1 m' t sF g2 g1 (fun f hf' => by
                rcases List.mem_cons.mp hf' with rfl | hf'
                · show (T a != 0) = pol; rw [hc]; cases pol <;> rfl
                · exact hf f hf') e1 with r | ⟨e, r1, r2⟩
              · exact .inl r
              · exact .inr ⟨e, List.mem_append.mpr (.inl r1), r2⟩
          · cases hw
        · cases hw
      · cases hw
    · cases hw

#trjitt_verify_axioms walk_sound

end
end Trjitt.Decompile.TapeCode
