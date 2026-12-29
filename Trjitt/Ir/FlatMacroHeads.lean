-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroGhost
import Trjitt.Ir.OpHeadsFusion

/-!
# Fused programs start their blocks at operations

`scanned_heads` is main's `Scanned.heads` for any table of degrees that keeps the four promises of `Degs`; main's own proof wants the table of `buildExactFlow`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Backend.Reach

/-- What the fusion needs of the degrees. -/
structure Degs (p : PackedIrProg) (flow : ExactFlow) : Prop where
  noCallReg : flow.hasCallReg = false → ∀ q < p.numSlots, ∀ r, p.getSlot q ≠ .callReg r
  free : ∀ q < p.numSlots, ¬ flow.inDegOf q ≥ 3 → Free p q
  one  : ∀ a < p.numSlots, ∀ b < p.numSlots, ∀ q < p.numSlots, HasFlowEdge p a q → HasFlowEdge p b q → flow.inDegOf q = 1 → a = b
  two  : ∀ a < p.numSlots, ∀ b < p.numSlots, ∀ c < p.numSlots, ∀ q < p.numSlots, HasFlowEdge p a q → HasFlowEdge p b q → HasFlowEdge p c q → flow.inDegOf q = 2 →
    a = b ∨ a = c ∨ b = c

theorem ghost_degs {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) : Degs p (ghost p E) := by
  have d1 : ∀ {q}, q < p.numSlots → (ghost p E).inDegOf q = 1 → 0 < q ∧ E.D.get! q &&& 3 = 0 := fun {q} hq e => by
    rw [ghost_deg, ite_eq_left hq] at e
    unfold degOf at e
    split at e
    · cases e
    · split at e
      · rename_i h _; exact ⟨by omega, by assumption⟩
      · split at e <;> cases e
  have d2 : ∀ {q}, q < p.numSlots → (ghost p E).inDegOf q = 2 → 0 < q ∧ E.D.get! q &&& 3 = 3 := fun {q} hq e => by
    rw [ghost_deg, ite_eq_left hq] at e
    unfold degOf at e
    split at e
    · cases e
    · split at e
      · cases e
      · split at e
        · exact ⟨by omega, by assumption⟩
        · cases e
  refine ⟨fun hc q hq r => ?_, fun q hq hd => ?_, fun a ha b hb q hq e1 e2 hd => ?_, fun a ha b hb c hc q hq e1 e2 e3 hd => ?_⟩
  · exact scanProgFlags_noCallReg (h.callx ▸ hc) hq r
  · have : (ghost p E).inDegOf q = 1 ∨ (ghost p E).inDegOf q = 2 := by
      rw [ghost_deg, ite_eq_left hq] at hd ⊢
      unfold degOf at hd ⊢
      by_cases c0 : q = 0
      · rw [ite_eq_left c0] at hd; exact absurd (by decide) hd
      rw [ite_eq_right c0] at hd ⊢
      by_cases c1 : E.D.get! q &&& 3 = 0
      · rw [ite_eq_left c1]; exact .inl rfl
      rw [ite_eq_right c1] at hd ⊢
      by_cases c2 : E.D.get! q &&& 3 = 3
      · rw [ite_eq_left c2]; exact .inr rfl
      · rw [ite_eq_right c2] at hd; exact absurd (by decide) hd
    rcases this with e | e
    · obtain ⟨q0, z⟩ := d1 hq e; exact (h.ways.one q hq q0 z).1
    · obtain ⟨q0, z⟩ := d2 hq e; exact (h.ways.two q hq q0 z).1
  · obtain ⟨q0, z⟩ := d1 hq hd; exact (h.ways.one q hq q0 z).2 a ha b hb e1 e2
  · obtain ⟨q0, z⟩ := d2 hq hd; exact (h.ways.two q hq q0 z).2 a ha b hb c hc e1 e2 e3

theorem scanned_heads {p out : PackedIrProg} {fl : ProgFlags} {flow : ExactFlow} (S : Scanned p fl flow out)
    (X : Degs p flow) (hfl : fl = scanProgFlags p)
    (hlt : p.entryPc < p.numSlots) (F : HeadsWf p) : HeadsWf out := by
  have down : ∀ {a b}, Strides out a b → Strides p 0 a → Strides p 0 b := S.down
  -- an operation of the input is one of the output, or covered by a fused one
  have cover : ∀ {i}, Strides p 0 i → ∀ m a, Strides out 0 a → a ≤ i → i - a ≤ m →
      Strides out 0 i ∨ ∃ a n, Strides out 0 a ∧ a < i ∧ i < a + n ∧ Fired p fl flow out a n := by
    intro i hi m
    induction m with
    | zero => intro a ha h1 h2; obtain rfl : a = i := by omega
              exact .inl ha
    | succ m ih =>
      intro a ha h1 h2
      by_cases e : a = i
      · subst e; exact .inl ha
      by_cases h3 : a + (out.getSlot a).slotStride ≤ i
      · have := (out.getSlot a).slotStride_pos
        exact ih _ ha.snoc h3 (by omega)
      · rcases S.slots a with e | ⟨n, G⟩
        · rw [e] at h3
          exact ((down ha (.refl _)).not_inside hi (by omega) (by omega)).elim
        · obtain ⟨d, G', -⟩ := G.span
          rw [G'.stride] at h3
          exact .inr ⟨a, n, ha, by omega, by omega, G⟩
  have up : ∀ {i}, Strides p 0 i → (∀ a n, Strides out 0 a → a < i → i < a + n → ¬ Fired p fl flow out a n) → Strides out 0 i :=
    fun {i} hi h => (cover hi i 0 (.refl _) (Nat.zero_le _) (by omega)).resolve_right
      fun ⟨a, n, h1, h2, h3, h4⟩ => h a n h1 h2 h3 h4
  have small : ∀ {a n i}, a < i → i < a + n → Fired p fl flow out a n → ¬ flow.inDegOf i ≥ 3 := fun {a n i} h1 h2 G hd => by
    obtain ⟨d, -, hs⟩ := G.span
    have := ((safe_spec hs).2 (i - a) (by omega) (by omega)).2
    rw [show a + (i - a) = i by omega] at this
    rw [this] at hd
    split at hd <;> exact absurd hd (by decide)
  -- every edge into a covered slot starts in its span
  have inside : ∀ {a n i s}, Strides out 0 a → a < i → i < a + n → Fired p fl flow out a n → Strides p 0 s → s < p.numSlots →
      HasFlowEdge p s i → a ≤ s ∧ s < a + n := by
    intro a n i s ha h1 h2 G hs hsn he
    have hle := G.le
    obtain ⟨d, G', hs'⟩ := G.span
    obtain ⟨-, hd⟩ := (safe_spec hs').2 (i - a) (by omega) (by omega)
    obtain ⟨⟨j, j1, j2⟩, two⟩ := G'.into (i - a) (by omega) (by omega)
    rw [show a + (i - a) = i by omega] at hd j2 two
    by_cases e : i - a = d
    · rw [ite_eq_left e] at hd
      obtain ⟨x, y, x1, y1, xy, ex, ey⟩ := two e
      rcases X.two (a + x) (by omega) (a + y) (by omega) s hsn i (by omega) ex ey he hd with h | h | h <;> omega
    · rw [ite_eq_right e] at hd
      have := X.one s hsn (a + j) (by omega) i (by omega) he j2 hd
      omega
  refine .of_edges ?_ (fun _ => ?_) (fun i hi h => ?_) fun q i hq hlt ht hm hi => ?_
  · rw [S.num, S.bits]; exact F.bits
  · rw [S.entry]
    refine up (F.entry hlt) fun a n _ h1 h2 G => ?_
    obtain ⟨d, -, hs⟩ := G.span
    exact ((safe_spec hs).2 (p.entryPc - a) (by omega) (by omega)).1 (by omega)
  · rw [S.num] at hi
    refine up (F.leader hi (S.leaders i h)) fun a n _ h1 h2 G => ?_
    obtain ⟨d, -, hs⟩ := G.span
    obtain ⟨s1, s2⟩ := safe_spec hs
    rcases G.clears (i - a) (by omega) (by omega) (by rw [show a + (i - a) = i by omega]; exact h) with e | ⟨hc, hf⟩
    · exact (s2 (i - a) (by omega) (by omega)).1 e
    · cases hh : flow.hasCallReg with
      | true => rw [s1 hh] at hf; cases hf
      | false =>
        have hle := G.le
        rw [hfl] at hc
        rcases scanFlagsLoop_callReg p _ _ _ hc with h | ⟨q, r, -, q2, q3⟩
        · cases h
        · exact X.noCallReg hh q (by omega) r q3
  · rw [S.num] at hlt hi
    have hq' := hq.snoc
    have pq := down hq (.refl _)
    rcases S.slots q with e | ⟨nq, Q⟩
    · -- an operation the pass left alone
      rw [e] at ht hm hq'
      have hm' := mem_starts_congr (fun j _ => S.empty j) hi hm
      refine up (F.lands pq hlt ht hm' hi) fun a n ha h1 h2 G => ?_
      have by_edge : HasFlowEdge p q i → False := fun he => by
        obtain ⟨b1, b2⟩ := inside ha h1 h2 G pq hlt he
        obtain ⟨d, G', -⟩ := G.span
        by_cases c : a = q
        · subst c
          have := G'.unit 0 (by omega)
          rw [Nat.add_zero, ← e, G'.stride] at this
          omega
        · exact ha.not_inside hq (by omega) (by rw [G'.stride]; exact b2)
      have fr : Free p i := X.free i hi (small h1 h2 G)
      have hop : p.getSlot q = p.getSlot q := rfl
      generalize ho : p.getSlot q = op at hm' ht
      cases op with
      | ja off => exact by_edge (by unfold HasFlowEdge; rw [ho]; exact List.mem_singleton.mp hm')
      | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg | fusedCmpBranch =>
        refine by_edge (by
          unfold HasFlowEdge; rw [ho]
          rcases List.mem_cons.mp hm' with h | h
          · exact .inl h
          · exact .inr (List.mem_singleton.mp h))
      | callImm t =>
        have hm' : i ∈ (if p.getSlot t.toNat == .empty then [q + 1] else [t.toNat, q + 1]) := hm'
        have next : i = q + 1 → False := fun e => fr.behind q e.symm (.inl (by rw [ho]; rfl))
        split at hm'
        · exact next (List.mem_singleton.mp hm')
        · rename_i ne
          rcases List.mem_cons.mp hm' with h | h
          · subst h
            exact fr.callee (fun e => ne (by rw [e]; rfl)) q hlt t ho rfl
          · exact next (List.mem_singleton.mp h)
      | callSyscall t => exact fr.behind q (List.mem_singleton.mp hm').symm (.inl (by rw [ho]; rfl))
      | callReg | exit => cases hm'
      | macroOp k sp =>
        cases k with
        | pubkeyEqBranch =>
          refine by_edge (by
            unfold HasFlowEdge; rw [ho]
            rcases List.mem_cons.mp hm' with h | h
            · exact .inl h
            · exact .inr (List.mem_singleton.mp h))
        | _ => cases ht
      | _ => cases ht
    · -- a fused branch
      obtain ⟨d, Q', -⟩ := Q.span
      obtain ⟨-, chain, two, goes⟩ := Q'.branch ht
      have hle := Q.le
      rcases goes _ _ hm with rfl | he
      · rwa [Q'.stride] at hq'
      have pl : Strides p 0 (q + (nq - 1)) := pq.trans (strides_unit fun j hj => Q'.unit j (by omega))
      refine up (edge_lands F pl (by omega) hi he) fun a n ha h1 h2 G => ?_
      obtain ⟨b1, b2⟩ := inside ha h1 h2 G pl (by omega) he
      obtain ⟨da, G', hs'⟩ := G.span
      by_cases c : a = q
      · subst c
        obtain rfl : n = nq := G'.stride.symm.trans Q'.stride
        obtain ⟨dz, -, -, -⟩ := G'.branch ht
        have hd := ((safe_spec hs').2 (i - a) (by omega) (by omega)).2
        rw [ite_eq_right (by omega), show a + (i - a) = i by omega] at hd
        have e2 := chain (i - a - 1) (by omega)
        rw [show a + (i - a - 1) + 1 = i by omega] at e2
        have := X.one _ (by omega) _ (by omega) i hi he e2 hd
        omega
      · by_cases c2 : a < q
        · exact ha.not_inside hq c2 (by rw [G'.stride]; omega)
        · exact hq.not_inside ha (by omega) (by rw [Q'.stride]; omega)

#trjitt_verify_axioms scanned_heads

end Trjitt.Ir.FlatOptimizer
