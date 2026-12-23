-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionRetCheck
import Trjitt.Decompile.FissionTapeSound

/-!
# What `retOk` is worth

`retOk_sound`: on accounts where the tape's guards hold, the program returns the bytes the named values have, and it is the one
that set them.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

section
variable {E : World} {X : XEnv} {δ : Nat → Int}

theorem retWords_spec (hX : XOk E X δ) {vals : Array Atom} (hv : Canon E vals) {A : Nat → UInt8} : ∀ (n : Nat) (cs : List Cell) (l : List Nat) (k : Nat),
    (∀ a ∈ l, a < vals.size) → Says E (noFrame X) A k cs →
    Spec E (retWords X vals n cs l) fun b => b = true → ∀ i, i < cs.length → A (k + i) = byteOf (E.T.getD (l.getD (i / 8) 0) 0) (i % 8) := by
  intro n
  induction n with
  | zero =>
    intro cs l k _ _
    unfold retWords
    exact Spec.pure fun h i hi => by rw [List.isEmpty_iff.mp h] at hi; exact absurd hi (by simp)
  | succ n ih =>
    intro cs l k hl hA
    unfold retWords
    split
    · rename_i he
      exact Spec.pure fun _ i hi => by rw [List.isEmpty_iff.mp he] at hi; exact absurd hi (by simp)
    · cases l with
      | nil => exact Spec.pure fun h => by cases h
      | cons a l =>
        dsimp only
        refine Spec.bind ((hA.take 8).word hX (by simp only [List.length_take]; omega)) fun x hx => Spec.ite (fun e => ?_) fun _ => Spec.pure fun h => by cases h
        refine (ih (cs.drop 8) l (k + 8) (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (hA.drop 8)).mono fun b hb hbt i hi => ?_
        by_cases h8 : i < 8
        · have hw := hx i h8
          rw [if_pos (by simp only [List.length_take]; omega), e, hv a (hl a (List.mem_cons_self ..))] at hw
          rw [show i / 8 = 0 by omega, show i % 8 = i by omega]
          exact hw.symm
        · have := hb hbt (i - 8) (by simp only [List.length_drop]; omega)
          rw [show k + 8 + (i - 8) = k + i by omega] at this
          rw [this, show i / 8 = (i - 8) / 8 + 1 by omega, List.getD_cons_succ, show (i - 8) % 8 = i % 8 by omega]

theorem charge_le (τ : XSt) (h : τ.calls = []) : charge E τ ≤ τ.used + (τ.hops.map (·.2)).sum := by
  have a1 : (τ.hops.map fun h => if h.1.val E = 0 then h.2 else 0).sum ≤ (τ.hops.map (·.2)).sum := by
    generalize τ.hops = l
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih => simp only [List.map_cons, List.sum_cons]; split <;> omega
  unfold charge
  rw [h]
  simp only [List.map_nil, List.sum_nil]
  omega

end

/-- **What the program returns.** `vals`: the tape's values on the accounts `M`. Started with `L` units, at least as many as the
certificate names, with the system calls of any depth, the program of the shape's one instruction ends well, and has set the bytes
`retByte vals r`, `r.len` of them. -/
theorem retOk_sound {Ps : Array Prog} {c : Cert} {r : RetHint} (hc : retOk Ps c r = true) {base : Handlers} {M : Mem} {fin : TSt}
    (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) (hD : Distinct c.shape M) (hrun : trun Ps c.tape M c.tape.ops.toList { vals := c.tape.consts } = some fin)
    {L : Nat} (hL : c.limit ≤ L) (hL' : L < 2 ^ 40) {n : Nat} (hn : L ≤ n) :
    ∃ x, c.shape.ixs.toList = [x] ∧ ∃ M' cu ret,
      runProgram c.shape M Ps base n 9 (fun _ => 2 ^ 24 - 8) x.pid (x.accts.toList.map c.shape.useOf) (c.shape.top 0) (c.shape.ixByte M 0) x.data.size (c.shape.start M) L =
        some (.ok M' cu ret) ∧
      ret.1.size = r.len ∧ (∀ i, i < r.len → ret.1.get! i = retByte (fun a => fin.vals.getD a 0) r i) ∧ (0 < r.len → ret.2 = (c.shape.acct x.pid).key.getD .empty) := by
  unfold retOk at hc
  cases hr : (retTM Ps c r).run {} with
  | error e => rw [hr] at hc; cases hc
  | ok q =>
    obtain ⟨un, T⟩ := q
    rw [hr] at hc
    dsimp only at hc
    have okT := exists_world hc Ps fin.vals M
    generalize hE : ({ Ps := Ps, T := fin.vals, M := M, V := nodeV Ps fin.vals M T, M1 := M } : World) = E at okT
    have eP : E.Ps = Ps := by rw [← hE]
    have eT : E.T = fin.vals := by rw [← hE]
    have eM : E.M = M := by rw [← hE]
    refine (?_ : Spec E (retTM Ps c r) fun _ => _) {} un T hr okT
    clear hr okT hc hE un T
    unfold retTM
    refine Spec.bind (envTM_spec eP eT eM hrun) fun q hq => ?_
    obtain ⟨vals, X⟩ := q
    obtain ⟨-, -, vn, vc, ⟨δ, hX⟩, hC, hXP, hXT⟩ := hq
    dsimp only at vn vc hX hC hXP hXT ⊢
    split
    · rename_i x hx
      have hxi : X.T.ixs[0]? = some x := by
        rw [hXT, ← Array.getElem?_toList, hx]; rfl
      have h0 : (L : Int) < 2 ^ 40 := by omega
      have hA0 : AcctRel E X ({ pc := 0, regs := #[], stk0 := 0 } : XSt).fixed ({ pc := 0, regs := #[], stk0 := 0 } : XSt).moved (X.T.start E.M) :=
        ⟨fun a c h => by simp at h, fun a v c h => by simp at h, fun a => .inl rfl⟩
      refine Spec.bind (program_spec (c0 := L) (base := base) (n := n) hX hC (by rw [eP, hXP]) (by rw [hXT, eM]; exact hD) h0 (by rw [hXP, hXT, eM]; exact hS) (by omega)
        9 (some (X.T.top 0)) _ _ _ _ _ _ (X.T.top 0) (X.T.ixByte E.M 0) (.inl rfl) (ixCells_ok hxi) hA0) fun q hq => Spec.guard fun hz => ?_
      split
      · rename_i cs hcs
        refine Spec.guard fun hg => ?_
        obtain ⟨g1, g2, g3, g4, g5⟩ := hg
        have hch := charge_le (E := E) q.2 g4
        obtain ⟨M', rt, e1, -, e3, -⟩ := (hq (by omega)).1 hz
        obtain ⟨r1, r2, r3⟩ := e3 cs hcs
        refine Spec.bind (retWords_spec hX vc (A := rt.1.get!) cs.length cs r.words.toList 0 (fun a ha => ?_) fun i hi => by rw [Nat.zero_add]; exact r2 i hi) fun b hb => Spec.ensure fun hbt => ?_
        · have := Array.all_eq_true.mp g2
          obtain ⟨j, hj, e⟩ := List.getElem_of_mem ha
          have := this j (by simpa using hj)
          rw [vn, ← e]
          simpa using this
        · refine ⟨x, hx, M', (L : Int) - charge E q.2, rt, ?_, by rw [r1, g1], fun i hi => ?_, fun hp => ?_⟩
          · rw [show (ixCells 0 x).length = x.data.size by simp [ixCells], hXT, hXP, eM] at e1
            simpa [charge] using e1
          · have := hb hbt i (by omega)
            rw [Nat.zero_add] at this
            rw [this, eT]; rfl
          · rw [r3, g3 hp, hXT]
      · exact Spec.fail
    · exact Spec.fail

#trjitt_verify_axioms retOk_sound

end Trjitt.Decompile.FissionCert
