-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Step

/-!
# Every run is one of the runs explored
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary

variable {p : VerifiedProgram} {W : World p} {ρ : Nat → UInt64} {F : Facts} {C : Ctx W}

/-! ## Calls -/

theorem takeRegs_sound {σ : Sy} {R : Regs} {m : W.Mem} (hr : Rel C ρ σ R m) : ∀ (n i : Nat) (l : List T),
    takeRegs σ i n = some l → l.length = n ∧ ∀ j, j < n → (l[j]?.getD (.k 0)).den ρ = R.get (i + j) := by
  intro n
  induction n with
  | zero => intro i l h; cases h; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro i l h
    simp only [takeRegs] at h
    split at h
    · rename_i t l' ht hl'
      cases h
      obtain ⟨h1, h2⟩ := ih _ _ hl'
      refine ⟨by simp [h1], fun j hj => ?_⟩
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]; exact (hr.regs _ _ ht).symm
      | succ j =>
        simp only [List.getElem?_cons_succ]
        rw [h2 j (by omega)]; congr 1; omega
    · cases h

/-- The first four values of a list of terms. -/
def val4 (ρ : Nat → UInt64) (x : List T) (i : Nat) : UInt64 := (x[i]?.getD (.k 0)).den ρ

theorem results_sound {k : Kind} {x out : List T} (h : results F k x = some out) :
    out.map (T.den ρ) = k.words (val4 ρ x 0) (val4 ρ x 1) (val4 ρ x 2) (val4 ρ x 3) ∧ 8 * out.length = k.outLen := by
  unfold results at h
  split at h
  · rename_i a0 a1 b0 b1
    cases h
    refine ⟨?_, rfl⟩
    simp only [List.map_cons, List.map_nil, den_mkMul, den_mkAdd, den_mkMulhi]
    simp only [Kind.words, val4, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    generalize a0.den ρ = a0, a1.den ρ = a1, b0.den ρ = b0, b1.den ρ = b1
    have e : nat2 (a0 * b0) (highW (a0.toNat * b0.toNat) + (a0 * b1 + a1 * b0)) = nat2 a0 a1 * nat2 b0 b1 % 2 ^ 128 := by
      unfold nat2
      simp only [UInt64.toNat_add, UInt64.toNat_mul, highW_toNat]
      have e1 : (a0.toNat + 2 ^ 64 * a1.toNat) * (b0.toNat + 2 ^ 64 * b1.toNat) =
          a0.toNat * b0.toNat + 2 ^ 64 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) + 2 ^ 128 * (a1.toNat * b1.toNat) := by
        rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]
        simp only [Nat.add_mul, Nat.mul_add]
        have : a0.toNat * (2 ^ 64 * b1.toNat) = 2 ^ 64 * (a0.toNat * b1.toNat) := by ac_rfl
        have : 2 ^ 64 * a1.toNat * b0.toNat = 2 ^ 64 * (a1.toNat * b0.toNat) := by ac_rfl
        have : 2 ^ 64 * a1.toNat * (2 ^ 64 * b1.toNat) = 2 ^ 64 * 2 ^ 64 * (a1.toNat * b1.toNat) := by ac_rfl
        omega
      rw [e1]
      omega
    obtain ⟨w1, w2⟩ := words_eq e
    rw [w1, w2]
  · rename_i a0 a1 s z
    cases h
    refine ⟨?_, rfl⟩
    simp only [List.map_cons, List.map_nil, Kind.words, val4, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    congr 1
    split
    · rename_i he; subst he; simp only [T.den, Fn.eval, UInt64.zero_shiftLeft, ite_self]
    · rfl
  · rename_i a0 a1 s z
    cases h
    refine ⟨?_, rfl⟩
    simp only [List.map_cons, List.map_nil, Kind.words, val4, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    congr 2
    split
    · rename_i he; subst he; simp only [T.den, Fn.eval, UInt64.zero_shiftRight, ite_self]
    · rfl
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem results_div {k : Kind} {x out : List T} (hk : k.divides = true) (h : results F k x = some out) :
    x = [A0, A1, B0, B1] := by
  unfold results at h
  split at h
  · cases hk
  · cases hk
  · cases hk
  · split at h
    · rename_i he; exact he
    · cases h
  · cases h

/-- A cell whose value is known may be entered. -/
theorem Rel.know {σ : Sy} {R : Regs} {m : W.Mem} (h : Rel C ρ σ R m) {c : Bool × Nat} {t : T} (hc : C.legal c)
    (hv : W.load m .b8 (C.addr c) = some (t.den ρ)) : Rel C ρ (σ.put c t) R m := by
  refine ⟨h.len, h.regs, fun x hx => ?_, h.frame⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hc, hv⟩
  · simp only [Sy.drop, List.mem_filter] at hx
    exact h.cells x hx.1

theorem Rel.putAll {R : Regs} {m : W.Mem} : ∀ (l : List T) (σ : Sy) (b : Bool) (o : Nat), Rel C ρ σ R m →
    (∀ i t, l[i]? = some t → C.legal (b, o + 8 * i) ∧ W.load m .b8 (C.addr (b, o + 8 * i)) = some (t.den ρ)) →
    Rel C ρ (putAll σ (b, o) l) R m := by
  intro l
  induction l with
  | nil => intro σ b o h _; exact h
  | cons t l ih =>
    intro σ b o h hv
    obtain ⟨h1, h2⟩ := hv 0 t rfl
    refine ih (σ.put (b, o) t) b (o + 8) (h.know h1 h2) fun i u hu => ?_
    have := hv (i + 1) u hu
    rw [show o + 8 * (i + 1) = o + 8 + 8 * i by omega] at this
    exact this

/-! ## The specifications a run may use -/

structure EnvOk (e : Env) (C : Ctx W) : Prop where
  prog : e.p = p
  len : e.len = C.len
  depth : e.depth = C.d
  bump : 4096 ≤ (bump p).toNat
  specs : ∀ f s, e.specs.lookup f = some s → CertIn W f s

theorem addr_step (C : Ctx W) (b : Bool) (o i : Nat) : C.addr (b, o + i) = C.addr (b, o) + UInt64.ofNat i := by
  unfold Ctx.addr
  dsimp only
  rw [UInt64.ofNat_add]
  split <;> grind

/-- The registers a callee starts with. -/
def inside (p : VerifiedProgram) (R : Regs) : Regs := R.set 10 (R.get 10 + bump p)

theorem inside_get (R : Regs) (i : Nat) : (inside p R).get i = if i = 10 then R.get 10 + bump p else R.get i := by
  unfold inside
  rw [Regs.get_set]
  by_cases h : i = 10
  · subst h; rfl
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- The callee's contract holds where a caller that keeps to its own frame calls it. -/
theorem call_pre (hp : C.Pre) (hbump : 4096 ≤ (bump p).toNat) {d len : Nat} {pc : Nat} {R : Regs} {m : W.Mem} {o : Nat}
    (hf : C.Frame m) (h10 : R.get 10 = C.sp) (hd : d < C.d) (ho : o + len ≤ 4096)
    (h1 : len = 0 ∨ R.get 1 = C.addr (false, o)) : Pre W d len (W.push C.s0 R pc) ((inside p R).get 10) ((inside p R).get 1) m := by
  have g10 : (inside p R).get 10 = C.sp + bump p := by rw [inside_get, ite_eq_left rfl, h10]
  have g1 : (inside p R).get 1 = R.get 1 := by rw [inside_get, ite_eq_right (by decide)]
  rw [g10, g1]
  have hlow := hp.low
  have hhigh := hp.high
  have hmul : (d + 1) * (bump p).toNat ≤ C.d * (bump p).toNat := Nat.mul_le_mul_right _ hd
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have t10 : (C.sp + bump p).toNat = C.sp.toNat + (bump p).toNat := by
    rw [UInt64.toNat_add]; omega
  refine ⟨by rw [t10]; omega, by rw [t10]; omega, fun i hi o ho => ?_, W.room_push (W.room_le hp.room (by omega)), ?_, ?_, ?_⟩
  · have := hf.own _ (hp.frames (i + 1) (by omega) o ho)
    rw [show C.sp + bump p + UInt64.ofNat (i * (bump p).toNat) = C.sp + UInt64.ofNat ((i + 1) * (bump p).toNat) by
      rw [Nat.add_mul, Nat.one_mul, UInt64.ofNat_add, UInt64.ofNat_toNat]; grind]
    exact this
  · rcases h1 with h1 | h1
    · exact .inr h1
    · left; rw [h1, own_toNat hp (by omega)]; have := C.sp.toNat_lt; omega
  · intro i hi _
    rcases h1 with h1 | h1
    · omega
    · rw [h1, ← addr_step]
      exact hf.ok _ (addr_writable hp (show C.legal (false, o + i) by unfold Ctx.legal; simp; omega))
  · rcases h1 with h1 | h1
    · exact .inl h1
    · right; left; rw [h1, t10, own_toNat hp (by omega)]; omega

/-- What the caller keeps, its callee keeps. -/
theorem kept_call (hp : C.Pre) (hbump : 4096 ≤ (bump p).toNat) {d len o : Nat} {sp ret : UInt64}
    (h10 : sp = C.sp + bump p) (hd : d < C.d) (ho : o + len ≤ 4096)
    (h1 : len = 0 ∨ ret = C.addr (false, o)) {b : UInt64} {n : Nat}
    (hk : OffFrames p C.d C.sp b n) : Kept p d len sp ret b n := by
  have hlow := hp.low
  have hhigh := hp.high
  have hmul : (d + 1) * (bump p).toNat ≤ C.d * (bump p).toNat := Nat.mul_le_mul_right _ hd
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have t10 : (C.sp + bump p).toNat = C.sp.toNat + (bump p).toNat := by
    rw [UInt64.toNat_add]; omega
  unfold OffFrames at hk
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact .inl h1
    · right; unfold Apart; rw [h1, own_toNat hp (by omega)]; omega
  · unfold OffFrames; rw [h10, t10]
    rcases hk with hk | hk
    · left; exact Nat.le_trans hk (by omega)
    · right; exact Nat.le_trans (by omega) hk

theorem operands_eq {a b c d : UInt64} {f : Nat → UInt64} (h2 : f 2 = a) (h3 : f 3 = b) (h4 : f 4 = c) {hi : Nat} (h5 : 5 < hi → f 5 = d) (h6 : hi ≤ 6) :
    ∀ i, 2 ≤ i → i < hi → operands a b c d i = f i := by
  intro i h1 hi'
  have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm
  · exact (h5 hi').symm

theorem back_get (R1 R : Regs) (i : Nat) (h6 : 6 ≤ i) (h : i ≤ 10) : (back R1 R).get i = R.get i := by
  have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem call_sound {e : Env} (hE : EnvOk e C) (hp : C.Pre) (hB : Base C ρ) (hg : Good e.div ρ) {σ τ : Sy} {R : Regs}
    {m : W.Mem} {f : Nat} {s : Spec} (hr : Rel C ρ σ R m) (hf : Fetch p σ.pc (.callImm f)) (hs : e.specs.lookup f = some s)
    (hd : s.depth < e.depth) (hdv : s.kind.divides = true → e.div = true)
    (ht : f < p.numSlots ∧ p.insns[f]!.isSome) (hc : callT F σ s = some τ) (hF : Holds ρ F) {c : Cost} (hcc : callCost F σ s = some c)
    (bk : Roles → Nat) :
    ∃ n R' m', n = c.eval bk (loops ρ) ρ ∧ n ≤ s.bound + 1 ∧ W.Go C.s0 σ.pc R m n τ.pc R' m' ∧ Rel C ρ τ R' m' := by
  rw [hE.depth] at hd
  unfold callT at hc
  split at hc
  · cases hc
  rename_i x hx
  split at hc
  · cases hc
  rename_i out hout
  split at hc
  rotate_left
  · cases hc
  rename_i h10
  replace h10 := h10.1
  have h10 : R.get 10 = C.sp := by rw [hr.regs 10 _ h10]; exact hB.sp
  obtain ⟨hwords, hlen⟩ := results_sound (ρ := ρ) hout
  -- the arguments
  have harg : ∀ i, i < (if s.kind = .shl ∨ s.kind = .shr then 3 else 4) →
      s.arg (inside p R) i = val4 ρ x i := by
    intro i hi
    unfold Spec.arg
    have hi4 : i < 4 := by split at hi <;> omega
    rw [inside_get, ite_eq_right (by split <;> omega)]
    unfold Spec.args at hx
    dsimp only at hx
    split at hx
    · rename_i hsk
      cases ha : takeRegs σ (if s.regs = true then 1 else 2) 3 with
      | none => rw [ha] at hx; cases hx
      | some l =>
        rw [ha] at hx; cases hx
        obtain ⟨l1, l2⟩ := takeRegs_sound hr _ _ _ ha
        rw [hsk] at hi
        simp at hi
        rw [← l2 i hi]; unfold val4
        rw [List.getElem?_append_left (by omega)]
    · rename_i hsk
      cases ha : takeRegs σ (if s.regs = true then 1 else 2) 3 with
      | none => rw [ha] at hx; cases hx
      | some l =>
        rw [ha] at hx; cases hx
        obtain ⟨l1, l2⟩ := takeRegs_sound hr _ _ _ ha
        rw [hsk] at hi
        simp at hi
        rw [← l2 i hi]; unfold val4
        rw [List.getElem?_append_left (by omega)]
    · obtain ⟨l1, l2⟩ := takeRegs_sound hr _ _ _ hx
      rw [← l2 i (by split at hi <;> omega)]; rfl
  have hw : s.words (inside p R) = out.map (T.den ρ) := by
    rw [hwords]; unfold Spec.words
    cases hsk : s.kind <;> rw [hsk] at harg <;> simp only [reduceCtorEq, or_self, or_false, or_true, ↓reduceIte, false_or] at harg
    all_goals first
      | rw [harg 0 (by omega), harg 1 (by omega), harg 2 (by omega), harg 3 (by omega)]
      | (rw [harg 0 (by omega), harg 1 (by omega), harg 2 (by omega)]; rfl)
  have hok : s.ok (inside p R) := by
    intro hdiv
    have hg := hg (hdv hdiv)
    have e2 : val4 ρ x 2 = ρ 4 ∧ val4 ρ x 3 = ρ 5 := by
      rw [results_div hdiv hout]; exact ⟨rfl, rfl⟩
    have h4 : ¬(s.kind = .shl ∨ s.kind = .shr) := by rintro (h | h) <;> rw [h] at hdiv <;> cases hdiv
    rw [harg 2 (by rw [ite_eq_right h4]; decide), harg 3 (by rw [ite_eq_right h4]; decide), e2.1, e2.2]
    exact hg
  have hcost : c.eval bk (loops ρ) ρ = s.steps (inside p R) + 1 := by
    unfold callCost at hcc
    split at hcc
    · rename_i hdiv
      split at hcc
      · rename_i hcl
        cases hcc
        have h4 : ¬(s.kind = .shl ∨ s.kind = .shr) := by rintro (h | h) <;> rw [h] at hdiv <;> cases hdiv
        rw [ite_eq_right h4] at harg
        have ex := results_div hdiv hout
        have := steps_within (ρ' := operands (s.arg (inside p R) 0) (s.arg (inside p R) 1)
          (s.arg (inside p R) 2) (s.arg (inside p R) 3)) (ρ := ρ) (Nat.le_refl 6)
          (operands_eq (by rw [harg 0 (by omega), ex]; rfl) (by rw [harg 1 (by omega), ex]; rfl) (by rw [harg 2 (by omega), ex]; rfl)
            (fun _ => by rw [harg 3 (by omega), ex]; rfl) (Nat.le_refl 6)) hcl.1 (.inr rfl)
        unfold Spec.steps
        rw [this]
        unfold Cost.steps Cost.eval
        rw [eval_inside hcl.2 bk (back := fun _ => 0)]
        dsimp only; omega
      · cases hcc
    · split at hcc
      · rename_i hcl
        rw [hx] at hcc
        cases hcc
        have hv := val_at hF x s.cost.w
        have hb6 : s.kind.vars ≤ 6 := by cases s.kind <;> decide
        have := steps_within (ρ' := operands (s.arg (inside p R) 0) (s.arg (inside p R) 1)
          (s.arg (inside p R) 2) (s.arg (inside p R) 3)) (ρ := put x ρ) hb6
          (operands_eq (harg 0 (by split <;> omega)).symm (harg 1 (by split <;> omega)).symm (harg 2 (by split <;> omega)).symm
            (fun h => (harg 3 (by
              split
              · rename_i hs; rcases hs with hs | hs <;> rw [hs] at h <;> exact absurd h (by decide)
              · omega)).symm) hb6) hcl.2 (.inl hcl.1)
        unfold Spec.steps
        rw [this]
        unfold Cost.steps Cost.eval
        rw [hcl.1, ← hv]
        simp only [Way.eval]; omega
      · cases hcc
  -- the call
  have run : ∀ o, o + s.len ≤ 4096 → (s.len = 0 ∨ R.get 1 = C.addr (false, o)) →
      ∃ n R1 m1, n = s.steps (inside p R) + 1 ∧ n ≤ s.bound + 1 ∧ W.Go C.s0 σ.pc R m n (σ.pc + 1) (back R1 R) m1 ∧
        Post W s (s.words (inside p R)) (inside p R) m R1 m1 := by
    intro o ho h1
    obtain ⟨n, pc1, R1, m1, h1, h2, h3, h4, h5⟩ := hE.specs f s hs (W.push C.s0 R σ.pc) (inside p R) m (call_pre hp hE.bump hr.frame h10 hd ho h1) hok
    exact ⟨n + 2, R1, m1, by omega, by omega, W.call hf ht.1 ht.2 (W.room_le hp.room (by omega)) h4 h3, h5⟩
  -- what the caller knew and still knows
  have regsOk : ∀ (R1 : Regs) i u,
      ({ σ with pc := σ.pc + 1, regs := (σ.regs.zipIdx.map fun (t, i) => if i < 6 then none else t) } : Sy).reg i = some u →
      (back R1 R).get i = u.den ρ := by
    intro R1 i u hu
    simp only [Sy.reg, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add] at hu
    cases hi : σ.regs[i]? with
    | none => rw [hi] at hu; cases hu
    | some v =>
      rw [hi] at hu
      simp only [Option.map_some, Option.getD_some] at hu
      split at hu
      · cases hu
      · have hlt : i < 11 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; rw [hr.len] at this; exact this
        rw [back_get _ _ i (by omega) (by omega)]
        exact hr.regs i u (by simp only [Sy.reg, hi, Option.getD_some]; exact hu)
  have hlen11 : (σ.regs.zipIdx.map fun (t, i) => if i < 6 then (none : Option T) else t).length = 11 := by simp [hr.len]
  have g10 : (inside p R).get 10 = C.sp + bump p := by rw [inside_get, ite_eq_left rfl, h10]
  have g1 : (inside p R).get 1 = R.get 1 := by rw [inside_get, ite_eq_right (by decide)]
  have frameOk : ∀ (R1 : Regs) (m1 : W.Mem) (o : Nat), o + s.len ≤ 4096 → (s.len = 0 ∨ R.get 1 = C.addr (false, o)) →
      Post W s (s.words (inside p R)) (inside p R) m R1 m1 → C.Frame m1 := by
    intro R1 m1 o ho h1 post
    have fr := post.frame
    refine ⟨fun w b hk => ?_, fun b h => fr.ok b (hr.frame.ok b h), fun b h => fr.own b (hr.frame.own b h)⟩
    rw [fr.loads w b (kept_call hp hE.bump g10 hd ho (by rw [g1]; exact h1) hk.2)]
    exact hr.frame.loads w b hk
  -- a cell away from the results is as it was
  have cellOk : ∀ (R1 : Regs) (m1 : W.Mem) (o : Nat), o + s.len ≤ 4096 → (s.len = 0 ∨ R.get 1 = C.addr (false, o)) →
      Post W s (s.words (inside p R)) (inside p R) m R1 m1 → ∀ y ∈ σ.cells,
      (s.len = 0 ∨ (y.1.1 != false || decide (y.1.2 + 8 ≤ o) || decide (o + s.len ≤ y.1.2)) = true) →
      C.legal y.1 ∧ W.load m1 .b8 (C.addr y.1) = some (y.2.den ρ) := by
    intro R1 m1 o ho h1 post y hy hne
    obtain ⟨hl, hv⟩ := hr.cells y hy
    refine ⟨hl, ?_⟩
    rw [post.frame.loads .b8 (C.addr y.1) ?_]
    · exact hv
    have hlow := hp.low
    have hhigh := hp.high
    have hbump := hE.bump
    have hmul : (s.depth + 1) * (bump p).toNat ≤ C.d * (bump p).toNat := Nat.mul_le_mul_right _ hd
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have t10 : (C.sp + bump p).toNat = (C.sp).toNat + (bump p).toNat := by
      rw [UInt64.toNat_add]; omega
    refine ⟨?_, ?_⟩
    · by_cases h0 : s.len = 0
      · exact .inl h0
      · right
        rw [g1, h1.resolve_left h0]
        exact (cells_apart hp (c := (false, o)) (n := s.len) (by omega) (by simpa using ho) hl (hne.resolve_left h0)).symm
    · unfold OffFrames
      rw [g10, t10, show MemWidth.b8.bytes.toNat = 8 from rfl]
      obtain ⟨⟨yb, yo⟩, yt⟩ := y
      unfold Ctx.legal at hl
      cases yb <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl
      · left; rw [own_toNat hp (by omega)]; omega
      · have := hp.apart
        unfold OffFrames at this
        rw [ret_toNat hp (by omega)]
        omega
  split at hc
  · rename_i hreg
    have hl0 : s.len = 0 := by unfold Spec.len; rw [ite_eq_left hreg]
    split at hc
    · rename_i a b
      cases hc
      obtain ⟨n, R1, m1, hnn, hn, reach, post⟩ := run 0 (by omega) (.inl hl0)
      refine ⟨n, back R1 R, m1, hnn.trans hcost.symm, hn, reach, ?_⟩
      have hin := post.inRegs hreg
      rw [hw] at hin
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hin
      have base : Rel C ρ { σ with pc := σ.pc + 1, regs := (σ.regs.zipIdx.map fun (t, i) => if i < 6 then none else t) } (back R1 R) m1 :=
        ⟨hlen11, regsOk R1, fun y hy => cellOk R1 m1 0 (by omega) (.inl hl0) post y hy (.inl hl0), frameOk R1 m1 0 (by omega) (.inl hl0) post⟩
      refine ⟨by simp [Sy.set, hr.len], fun i u hu => ?_, base.cells, base.frame⟩
      rw [set_reg (by simp [Sy.set, hr.len]), set_reg hlen11] at hu
      split at hu
      · rename_i h; cases hu; rw [← h.1]; exact hin.2.symm
      · split at hu
        · rename_i h; cases hu; rw [← h.1]; exact hin.1.symm
        · exact base.regs i u hu
    · cases hc
  · rename_i hreg
    have hreg : s.regs = false := by simpa using hreg
    have hl0 : s.len = 8 * out.length := by unfold Spec.len; rw [hreg, hlen]; rfl
    split at hc
    · cases hc
    rename_i r hr1
    split at hc
    · cases hc
    rename_i c hcp
    cases hc
    have hpos : 0 < 8 * out.length := by rw [hlen]; cases s.kind <;> decide
    obtain ⟨ha, hb'⟩ := place_sound hB hpos (.inl rfl) hcp
    obtain ⟨cb, co⟩ := c
    cases cb
    rotate_left
    · simp only [↓reduceIte] at hb'; omega
    simp only [Bool.false_eq_true, ↓reduceIte] at hb'
    have h1 : R.get 1 = C.addr (false, co) := by rw [hr.regs 1 _ hr1]; exact ha
    obtain ⟨n, R1, m1, hnn, hn, reach, post⟩ := run co (by omega) (.inr h1)
    refine ⟨n, back R1 R, m1, hnn.trans hcost.symm, hn, ?_, ?_⟩
    · have : ∀ (l : List T) (σ : Sy) (c : Bool × Nat), (putAll σ c l).pc = σ.pc := by
        intro l; induction l with
        | nil => intros; rfl
        | cons a l ih => intro σ c; exact (ih _ _).trans rfl
      rw [this]; exact reach
    · refine Rel.putAll out _ false co ⟨hlen11, regsOk R1, fun y hy => ?_, frameOk R1 m1 co (by omega) (.inr h1) post⟩ fun i u hu => ?_
      · simp only [Sy.drop, List.mem_filter] at hy
        exact cellOk R1 m1 co (by omega) (.inr h1) post y hy.1 (.inr (by rw [hl0]; exact hy.2))
      · have hi : i < out.length := (List.getElem?_eq_some_iff.mp hu).1
        refine ⟨by unfold Ctx.legal; simp only [Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
        rw [addr_step, ← h1, ← g1]
        refine post.inMem hreg i _ ?_
        rw [hw, List.getElem?_map, hu]; rfl

/-! ## One instruction -/

/-- Where a symbolic step leads. -/
def Leads (C : Ctx W) (ρ : Nat → UInt64) (σ : Sy) (R : Regs) (m : W.Mem) : Out → Prop
  | .bad => True
  | .trap => W.Trap C.s0 σ.pc R m
  | .go n c τ => ∀ bk, ∃ j R' m', j = c.eval bk (loops ρ) ρ ∧ j ≤ n ∧ W.Go C.s0 σ.pc R m j τ.pc R' m' ∧ Rel C ρ τ R' m'
  | .fork c t f => ∀ τ, τ = (if c.den ρ != 0 then t else f) → W.Go C.s0 σ.pc R m 1 τ.pc R m ∧ Rel C ρ τ R m

theorem branch_leads {σ : Sy} {R : Regs} {m : W.Mem} (hr : Rel C ρ σ R m) {off : Int16} {b : Bool} {c : Option (T × Bool)}
    (hc : ∀ t pol, c = some (t, pol) → b = ((t.den ρ != 0) == pol))
    (hs : W.Go C.s0 σ.pc R m 1 (if b then jumpTargetPc σ.pc off else σ.pc + 1) R m) :
    Leads C ρ σ R m (branch σ off c) := by
  unfold branch
  split
  · trivial
  · rename_i c pol
    replace hc := hc c pol rfl
    dsimp only
    split
    · rename_i v
      intro bk
      refine ⟨1, R, m, rfl, Nat.le_refl _, ?_, by split <;> exact hr.pc _⟩
      have e : (if (v != 0) = pol then ({ σ with pc := jumpTargetPc σ.pc off } : Sy) else { σ with pc := σ.pc + 1 }).pc =
          if b then jumpTargetPc σ.pc off else σ.pc + 1 := by
        rw [hc]
        show _ = if ((v != 0) == pol) = true then _ else _
        simp only [beq_iff_eq]
        split <;> rfl
      rw [e]; exact hs
    · split
      · rename_i hp; subst hp
        intro τ hτ
        subst hτ
        rw [is_true] at hc
        refine ⟨?_, by split <;> exact hr.pc _⟩
        rw [hc] at hs
        split <;> rename_i h <;> simp only [h] at hs <;> exact hs
      · rename_i hp
        have hp : pol = false := by simpa using hp
        subst hp
        intro τ hτ
        subst hτ
        rw [is_false] at hc
        refine ⟨?_, by split <;> exact hr.pc _⟩
        rw [hc] at hs
        split <;> rename_i h <;> simp only [h] at hs <;> exact hs

theorem off_ea (R : Regs) (r : Nat) (off : Int16) {a : T} (ha : R.get r = a.den ρ) :
    (mkAdd a (.k (off16 off))).den ρ = ea (R.get r) off := by
  rw [den_mkAdd, ha]; rfl

theorem exec_leads {e : Env} (hE : EnvOk e C) (hp : C.Pre) (hB : Base C ρ) (hg : Good e.div ρ) (hF : Holds ρ F)
    {σ : Sy} {R : Regs} {m : W.Mem} {i : Insn} (hr : Rel C ρ σ R m) (hf : Fetch p σ.pc i) :
    Leads C ρ σ R m (execT e F σ i) := by
  unfold execT
  split
  · -- alu64Imm
    rename_i op d imm
    split
    · trivial
    rename_i hv
    rw [hE.prog] at hv
    split
    · rename_i a ha
      split
      · rename_i v hv'
        intro _
        have hev := aluT_sound (ρ := ρ) hg hF (ver := p.version) (imm := true) (fun _ => hv) hv'
        have hev : evalAlu64 p.version op true (R.get d.toNat) (sext32To64 imm) = some (v.den ρ) := by
          by_cases hm : op = .mov
          · subst hm; exact hev
          · rw [ite_eq_right hm] at ha
            rw [hr.regs _ _ ha]; exact hev
        exact ⟨1, _, _, rfl, Nat.le_refl _, W.aluI hf hev, hr.set _ (fun u hu => by cases hu; rfl) _⟩
      · trivial
    · trivial
  · -- alu64Reg
    rename_i op d r
    split
    · rename_i hm; subst hm
      intro _
      exact ⟨1, _, _, rfl, Nat.le_refl _, W.aluR (v := R.get r.toNat) hf rfl, hr.set _ (fun u hu => hr.regs _ _ hu) _⟩
    · split
      · rename_i a b ha hb'
        split
        · rename_i ht
          unfold traps at ht
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
          exact W.trap hf ht.1 (by rw [hr.regs _ _ hb']; exact eqz_one hF ht.2)
        split
        · rename_i v hv'
          intro _
          have hev := aluT_sound (ρ := ρ) hg hF (ver := p.version) (imm := false) (fun h => by cases h) hv'
          rw [← hr.regs _ _ ha, ← hr.regs _ _ hb'] at hev
          exact ⟨1, _, _, rfl, Nat.le_refl _, W.aluR hf hev, hr.set _ (fun u hu => by cases hu; rfl) _⟩
        · trivial
      · trivial
  · -- lddw
    intro _
    exact ⟨1, _, _, rfl, Nat.le_refl _, W.lddw hf, hr.set _ (fun u hu => by cases hu; rfl) _⟩
  · -- ldx
    rename_i w d r off
    dsimp only
    generalize hc : ((σ.reg r.toNat).bind fun a => place e.len 8 (mkAdd a (.k (off16 off)))) = c
    cases c with
    | none => trivial
    | some c =>
      cases hv : σ.cell c with
      | none => simp only [Option.bind_some, hv]; trivial
      | some v =>
        simp only [Option.bind_some, hv]
        cases ha : σ.reg r.toNat with
        | none => rw [ha] at hc; cases hc
        | some a =>
          rw [ha] at hc
          simp only [Option.bind_some] at hc
          obtain ⟨hl1, hl2⟩ := hr.cells _ (cell_mem hv)
          obtain ⟨pa, pl⟩ := place_sound hB (by decide) (.inr (Nat.le_of_eq hE.len)) hc
          rw [off_ea R _ _ (hr.regs _ _ ha)] at pa
          simp only at hl2
          rw [← pa] at hl2
          cases w with
          | b8 =>
            intro _
            exact ⟨1, _, _, rfl, Nat.le_refl _, W.ldx hf hl2, hr.set _ (fun u hu => by cases hu; rfl) _⟩
          | b4 =>
            dsimp only
            split
            · rename_i hs
              intro _
              have hlow : W.load m .b4 (ea (R.get r.toNat) off) = some (v.den ρ &&& 0xFFFFFFFF) := by
                refine W.low ?_ hl2
                have hs : c.1 = false := by simpa using hs
                have hfr := hp.frames 0 (Nat.zero_le _)
                simp only [Nat.zero_mul, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hfr
                obtain ⟨cb, co⟩ := c
                simp only at hs; subst hs
                rw [pa]
                exact hr.frame.own _ (hfr co (by simpa using pl))
              exact ⟨1, _, _, rfl, Nat.le_refl _, W.ldx hf hlow,
                hr.set _ (fun u hu => by cases hu; exact (den_mkLow32 hF v).symm) _⟩
            · trivial
          | b1 => trivial
          | b2 => trivial
  · -- stx
    rename_i w d r off
    split
    · rename_i c hc
      cases ha : σ.reg d.toNat with
      | none => rw [ha] at hc; cases hc
      | some a =>
        rw [ha] at hc
        simp only [Option.bind_some] at hc
        obtain ⟨pa, pl⟩ := place_sound hB (by decide) (.inr (Nat.le_of_eq hE.len)) hc
        rw [off_ea R _ _ (hr.regs _ _ ha)] at pa
        have hlegal : C.legal c := by unfold Ctx.legal; rw [← hE.len]; exact pl
        obtain ⟨m', hm'⟩ := W.store_some (m := m) (a := ea (R.get d.toNat) off) (R.get r.toNat)
          (by rw [pa]; exact hr.frame.ok _ (addr_writable hp hlegal))
        have hm2 := hm'
        rw [pa] at hm2
        split
        · rename_i v hv
          intro _
          rw [hr.regs _ _ hv] at hm2
          exact ⟨1, _, _, rfl, Nat.le_refl _, W.stx hf hm', (hr.put hp hlegal hm2).pc _⟩
        · intro _
          exact ⟨1, _, _, rfl, Nat.le_refl _, W.stx hf hm', (hr.store hp hlegal hm2).pc _⟩
    · trivial
  · -- ja
    intro _
    exact ⟨1, _, _, rfl, Nat.le_refl _, W.ja hf, hr.pc _⟩
  · -- jcc64Imm
    rename_i c d off imm
    split
    · rename_i a ha
      dsimp only
      have hcs : ∀ t pol, condT e.div F c a (.k (sext32To64 imm)) = some (t, pol) → evalJcc64 c (R.get d.toNat) (sext32To64 imm) = ((t.den ρ != 0) == pol) := by
        intro t pol hc
        rw [hr.regs _ _ ha]; exact condT_sound hg hF hc
      split
      · split
        · rename_i v pol hq
          split
          · trivial
          · rename_i hne
            intro _
            have hb := hcs _ _ hq
            have hb : evalJcc64 c (R.get d.toNat) (sext32To64 imm) = false := by
              rw [hb]; simpa [T.den] using hne
            have := W.jccI (s := C.s0) (R := R) (m := m) hf (fun h => by rw [hb] at h; cases h)
            rw [hb] at this
            exact ⟨1, _, _, rfl, Nat.le_refl _, this, hr.pc _⟩
        · trivial
      · rename_i hsk
        exact branch_leads hr hcs (W.jccI hf fun _ => by rw [← hE.prog]; simpa using hsk)
    · trivial
  · -- jcc64Reg
    split
    · rename_i a b ha hb'
      refine branch_leads hr (fun t pol hc => ?_) (W.jccR hf)
      rw [hr.regs _ _ ha, hr.regs _ _ hb']; exact condT_sound hg hF hc
    · trivial
  · -- callImm
    split
    · rename_i f _ s hs
      split
      · trivial
      · rename_i hn
        split
        · rename_i τ c hc hcc
          intro bk
          simp only [not_or, Nat.not_le, Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false, ge_iff_le, hE.prog] at hn
          refine call_sound hE hp hB hg hr hf hs hn.1 hn.2.1 ⟨hn.2.2.1, ?_⟩ hc hF hcc bk
          have := hn.2.2.2
          cases h : p.insns[f]! <;> simp_all
        · trivial
    · trivial
  · trivial

/-! ## All ways -/

/-- **Every run is one that was explored**, and costs what was found: it comes to a return, to a division by zero or to the
marked place, in a state that was checked there. `bk`: what an arrival at the head of the loop around costs. -/
theorem explore_sound {e : Env} (hE : EnvOk e C) (hp : C.Pre) (hB : Base C ρ) (hg : Good e.div ρ) {head : Option Nat} {onExit onTrap : Facts → Sy → Bool} {onHead : Facts → Sy → Option Cost} (bk : Roles → Nat) :
    ∀ (fuel : Nat) (start : Bool) (n : Nat) (F : Facts) (σ : Sy) (c : Cost), explore e head onExit onHead onTrap fuel start n F σ = some c →
    ∀ (R : Regs) (m : W.Mem), Rel C ρ σ R m → Holds ρ F →
    ∃ j F' σ' R' m', j ≤ n ∧ W.Go C.s0 σ.pc R m j σ'.pc R' m' ∧ Rel C ρ σ' R' m' ∧ Holds ρ F' ∧
      ((head = some σ'.pc ∧ ∃ c', onHead F' σ' = some c' ∧ c.eval bk (loops ρ) ρ = j + c'.eval bk (loops ρ) ρ) ∨
        (c.eval bk (loops ρ) ρ = j + 1 ∧ j + 1 ≤ n ∧ Fetch p σ'.pc .exit ∧ onExit F' σ' = true) ∨
        (c.eval bk (loops ρ) ρ = j + 1 ∧ j + 1 ≤ n ∧ onTrap F' σ' = true ∧ W.Trap C.s0 σ'.pc R' m')) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro start n F σ c h R m hr hF
    rw [explore] at h
    split at h
    · rename_i hh
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hh
      exact ⟨0, F, σ, R, m, Nat.zero_le _, W.refl, hr, hF, .inl ⟨hh.2, c, h, (Nat.zero_add _).symm⟩⟩
    split at h
    rotate_left
    · cases h
    rename_i hlt
    rw [hE.prog] at hlt h
    split at h
    · rename_i hi
      split at h
      · rename_i hx
        cases h
        exact ⟨0, F, σ, R, m, Nat.zero_le _, W.refl, hr, hF, .inr (.inl ⟨rfl, by omega, ⟨hlt, hi⟩, hx.2⟩)⟩
      · cases h
    · rename_i i _ hi
      have hx := exec_leads hE hp hB hg hF hr ⟨hlt, hi⟩
      split at h
      · cases h
      · rename_i ho
        rw [ho] at hx
        split at h
        · rename_i hc
          cases h
          exact ⟨0, F, σ, R, m, Nat.zero_le _, W.refl, hr, hF, .inr (.inr ⟨rfl, by omega, hc.2, hx⟩)⟩
        · cases h
      · rename_i n' c1 τ ho
        rw [ho] at hx
        split at h
        rotate_left
        · cases h
        rename_i hn'
        obtain ⟨c2, h2, hs⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨j, R', m', hjc, hj, reach, hr'⟩ := hx bk
        obtain ⟨j2, F2, σ2, R2, m2, hj2, reach2, hr2, hF2, fin⟩ := ih _ _ _ _ _ h2 R' m' hr' hF
        have es : c.eval bk (loops ρ) ρ = j + c2.eval bk (loops ρ) ρ := by rw [Cost.eval_seq hs, ← hjc]
        refine ⟨j + j2, F2, σ2, R2, m2, by omega, W.trans reach reach2, hr2, hF2, ?_⟩
        rcases fin with ⟨g1, c', g2, g3⟩ | fin | fin
        · exact .inl ⟨g1, c', g2, by omega⟩
        · exact .inr (.inl ⟨by omega, by omega, fin.2.2⟩)
        · exact .inr (.inr ⟨by omega, by omega, fin.2.2⟩)
      · rename_i q t f ho
        rw [ho] at hx
        split at h
        rotate_left
        · cases h
        rename_i h1
        split at h
        · cases h
        rename_i a ha
        split at h
        · cases h
        rename_i b hb'
        injection h with h
        have hx := hx _ rfl
        have next : ∃ F' σ1 c1, σ1 = (if q.den ρ != 0 then t else f) ∧ Holds ρ F' ∧ explore e head onExit onHead onTrap fuel false (n - 1) F' σ1 = some c1 ∧
            (Cost.fork q a b).eval bk (loops ρ) ρ = c1.eval bk (loops ρ) ρ := by
          rw [Cost.eval_fork]
          cases hc : q.den ρ != 0
          · exact ⟨_, _, _, rfl, hF.cons (c := q) (b := false) hc, hb', rfl⟩
          · exact ⟨_, _, _, rfl, hF.cons (c := q) (b := true) hc, ha, rfl⟩
        obtain ⟨F', σ1, c1, e1, hF', he, ec⟩ := next
        rw [← e1] at hx
        obtain ⟨j2, F2, σ2, R2, m2, hj2, reach2, hr2, hF2, fin⟩ := ih _ _ _ _ _ he R m hx.2 hF'
        have es : c.eval bk (loops ρ) ρ = 1 + c1.eval bk (loops ρ) ρ := by
          rw [← ec, ← h]; unfold Cost.eval; dsimp only; omega
        refine ⟨1 + j2, F2, σ2, R2, m2, by omega, W.trans hx.1 reach2, hr2, hF2, ?_⟩
        rcases fin with ⟨g1, c', g2, g3⟩ | fin | fin
        · exact .inl ⟨g1, c', g2, by omega⟩
        · exact .inr (.inl ⟨by omega, by omega, fin.2.2⟩)
        · exact .inr (.inr ⟨by omega, by omega, fin.2.2⟩)
    · cases h

end Trjitt.Decompile.Udiv128
