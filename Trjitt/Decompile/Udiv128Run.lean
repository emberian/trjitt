-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Step

/-!
# Every run is one of the runs explored
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary

variable {ρ : Nat → UInt64} {F : Facts} {C : Ctx} {sys : SyscallHandler}

/-! ## Calls -/

theorem takeRegs_sound {σ : Sy} {R : Regs} {m : GuestMem} (hr : Rel C ρ σ R m) : ∀ (n i : Nat) (l : List T),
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
theorem Rel.know {σ : Sy} {R : Regs} {m : GuestMem} (h : Rel C ρ σ R m) {c : Bool × Nat} {t : T} (hc : C.legal c)
    (hv : m.loadWithCfg C.p.cfg .b8 (C.addr c) = some (t.den ρ)) : Rel C ρ (σ.put c t) R m := by
  refine ⟨h.len, h.regs, fun x hx => ?_, h.frame⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hc, hv⟩
  · simp only [Sy.drop, List.mem_filter] at hx
    exact h.cells x hx.1

theorem Rel.putAll {R : Regs} {m : GuestMem} : ∀ (l : List T) (σ : Sy) (b : Bool) (o : Nat), Rel C ρ σ R m →
    (∀ i t, l[i]? = some t → C.legal (b, o + 8 * i) ∧ m.loadWithCfg C.p.cfg .b8 (C.addr (b, o + 8 * i)) = some (t.den ρ)) →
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

structure EnvOk (sys : SyscallHandler) (e : Env) (C : Ctx) : Prop where
  prog : e.p = C.p
  len : e.len = C.len
  depth : e.depth = C.d
  bump : 4096 ≤ (bump C.p).toNat
  specs : ∀ f s, e.specs.lookup f = some s → Certified C.p sys f s

theorem addr_step (C : Ctx) (b : Bool) (o i : Nat) : C.addr (b, o + i) = C.addr (b, o) + UInt64.ofNat i := by
  unfold Ctx.addr
  dsimp only
  rw [UInt64.ofNat_add]
  split <;> grind

theorem St_getReg (s : VmState) (pc k : Nat) (R : Regs) (m : GuestMem) (r : Reg) : (St s pc k R m).getReg r = R.get r.toNat := by
  simp only [St, VmState.getReg, Regs.arr_get]

theorem enter_reg (p : VerifiedProgram) (c : VmState) (f : Nat) (hs : c.regs.size = 11) (i : Nat) :
    (enterCall p c f).regs[i]! = if i = 10 then c.regs[10]! + bump p else c.regs[i]! := by
  simp only [enterCall]
  split
  · rename_i h; subst h
    rw [getElem!_pos _ _ (by simp [hs])]
    simp [VmState.getReg, bump]
  · rename_i h
    by_cases hi : i < 11
    · rw [getElem!_pos _ _ (by simp [hs, hi]), getElem!_pos _ _ (by omega)]
      simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne (by omega) (Ne.symm h)
    · rw [getElem!_neg _ _ (by simp [hs]; omega), getElem!_neg _ _ (by omega)]

/-- The callee's contract holds where a caller that keeps to its own frame calls it. -/
theorem call_pre (hp : Pre C.p C.d C.len C.s0) (hbump : 4096 ≤ (bump C.p).toNat) {d len k : Nat} {pc : Nat} {R : Regs} {m : GuestMem} {f o : Nat}
    (hf : Frame C.p C.d C.len C.s0 m) (h10 : R.get 10 = C.s0.getReg 10) (hd : d < C.d) (ho : o + len ≤ 4096)
    (h1 : len = 0 ∨ R.get 1 = C.addr (false, o)) : Pre C.p d len (enterCall C.p (St C.s0 pc k R m) f) := by
  have hsz : (St C.s0 pc k R m).regs.size = 11 := rfl
  have g10 : (enterCall C.p (St C.s0 pc k R m) f).getReg 10 = C.s0.getReg 10 + bump C.p := by
    show (enterCall C.p (St C.s0 pc k R m) f).regs[10]! = _
    rw [enter_reg _ _ _ hsz, ite_eq_left rfl]
    show R.arr[10]! + _ = _
    rw [Regs.arr_get, h10]
  have g1 : (enterCall C.p (St C.s0 pc k R m) f).getReg 1 = R.get 1 := by
    show (enterCall C.p (St C.s0 pc k R m) f).regs[1]! = _
    rw [enter_reg _ _ _ hsz, ite_eq_right (by decide)]
    exact Regs.arr_get _ _
  have hlow := hp.low
  have hhigh := hp.high
  have hmul : (d + 1) * (bump C.p).toNat ≤ C.d * (bump C.p).toNat := Nat.mul_le_mul_right _ hd
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have t10 : (C.s0.getReg 10 + bump C.p).toNat = (C.s0.getReg 10).toNat + (bump C.p).toNat := by
    rw [UInt64.toNat_add]; omega
  refine ⟨by simp [enterCall, St, Regs.arr], hf.ext, by rw [g10, t10]; omega, by rw [g10, t10]; omega, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have := (hp.frames (i + 1) (by omega)).keep hf.layout
    rw [g10]
    rw [show C.s0.getReg 10 + bump C.p + UInt64.ofNat (i * (bump C.p).toNat) = C.s0.getReg 10 + UInt64.ofNat ((i + 1) * (bump C.p).toNat) by
      rw [Nat.add_mul, Nat.one_mul, UInt64.ofNat_add, UInt64.ofNat_toNat]; grind]
    exact this
  · have := hp.room
    simp only [enterCall, St, Array.size_push]; omega
  · rcases h1 with h1 | h1
    · exact .inr h1
    · left; rw [g1, h1, own_toNat hp (by omega)]; have := (C.s0.getReg 10).toNat_lt; omega
  · intro i hi
    rcases h1 with h1 | h1
    · omega
    · rw [g1, h1, ← addr_step]
      exact hf.writable _ _ (addr_writable hp (show C.legal (false, o + i) by unfold Ctx.legal; simp; omega))
  · rcases h1 with h1 | h1
    · exact .inl h1
    · right; left; rw [g1, h1, g10, t10, own_toNat hp (by omega)]; omega

/-- What the caller keeps, its callee keeps. -/
theorem kept_call (hp : Pre C.p C.d C.len C.s0) (hbump : 4096 ≤ (bump C.p).toNat) {d len o : Nat} {st : VmState}
    (h10 : st.getReg 10 = C.s0.getReg 10 + bump C.p) (hd : d < C.d) (ho : o + len ≤ 4096)
    (h1 : len = 0 ∨ st.getReg 1 = C.addr (false, o)) {b : UInt64} {n : Nat}
    (hk : OffFrames C.p C.d (C.s0.getReg 10) b n) : Kept C.p d len st b n := by
  have hlow := hp.low
  have hhigh := hp.high
  have hmul : (d + 1) * (bump C.p).toNat ≤ C.d * (bump C.p).toNat := Nat.mul_le_mul_right _ hd
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have t10 : (C.s0.getReg 10 + bump C.p).toNat = (C.s0.getReg 10).toNat + (bump C.p).toNat := by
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

theorem call_sound {e : Env} (hE : EnvOk sys e C) (hp : Pre C.p C.d C.len C.s0) (hB : Base C ρ) (hg : Good e.div ρ) {σ τ : Sy} {R : Regs}
    {m : GuestMem} {k N f : Nat} {s : Spec} (hr : Rel C ρ σ R m) (hf : Fetch C.p σ.pc (.callImm f)) (hs : e.specs.lookup f = some s)
    (hd : s.depth < e.depth) (hdv : s.kind.divides = true → e.div = true)
    (ht : f < C.p.numSlots ∧ C.p.insns[f]!.isSome) (hc : callT F σ s = some τ) (hb : Budget C.s0 N)
    (hk : k + (s.bound + 1) ≤ N) :
    ∃ n R' m', n ≤ s.bound + 1 ∧ Reaches C.p sys (St C.s0 σ.pc k R m) n (St C.s0 τ.pc (k + n) R' m') ∧ Rel C ρ τ R' m' := by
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
  have h10 : R.get 10 = C.s0.getReg 10 := by rw [hr.regs 10 _ h10]; exact hB.sp
  obtain ⟨hwords, hlen⟩ := results_sound (ρ := ρ) hout
  -- the arguments
  have hsz : (St C.s0 σ.pc k R m).regs.size = 11 := rfl
  have harg : ∀ i, i < (if s.kind = .shl ∨ s.kind = .shr then 3 else 4) →
      s.arg (enterCall C.p (St C.s0 σ.pc k R m) f) i = val4 ρ x i := by
    intro i hi
    unfold Spec.arg
    have hi4 : i < 4 := by split at hi <;> omega
    rw [enter_reg _ _ _ hsz, ite_eq_right (by split <;> omega)]
    show R.arr[_]! = _
    rw [Regs.arr_get]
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
  have hw : s.words (enterCall C.p (St C.s0 σ.pc k R m) f) = out.map (T.den ρ) := by
    rw [hwords]; unfold Spec.words
    cases hsk : s.kind <;> rw [hsk] at harg <;> simp only [reduceCtorEq, or_self, or_false, or_true, ↓reduceIte, false_or] at harg
    all_goals first
      | rw [harg 0 (by omega), harg 1 (by omega), harg 2 (by omega), harg 3 (by omega)]
      | (rw [harg 0 (by omega), harg 1 (by omega), harg 2 (by omega)]; rfl)
  have hok : s.ok (enterCall C.p (St C.s0 σ.pc k R m) f) := by
    intro hdiv
    have hg := hg (hdv hdiv)
    have e2 : val4 ρ x 2 = ρ 4 ∧ val4 ρ x 3 = ρ 5 := by
      rw [results_div hdiv hout]; exact ⟨rfl, rfl⟩
    have h4 : ¬(s.kind = .shl ∨ s.kind = .shr) := by rintro (h | h) <;> rw [h] at hdiv <;> cases hdiv
    rw [harg 2 (by rw [ite_eq_right h4]; decide), harg 3 (by rw [ite_eq_right h4]; decide), e2.1, e2.2]
    exact hg
  -- the call
  have run : ∀ o, o + s.len ≤ 4096 → (s.len = 0 ∨ R.get 1 = C.addr (false, o)) →
      ∃ n t, n ≤ s.bound + 1 ∧ Reaches C.p sys (St C.s0 σ.pc k R m) n (St C.s0 (σ.pc + 1) (k + n) (Regs.ofArray t.regs) t.mem) ∧
        (∀ i, 6 ≤ i → i ≤ 10 → (Regs.ofArray t.regs).get i = R.get i) ∧ Post C.p s (s.words (enterCall C.p (St C.s0 σ.pc k R m) f)) (enterCall C.p (St C.s0 σ.pc k R m) f) t ∧
        Pre C.p s.depth s.len (enterCall C.p (St C.s0 σ.pc k R m) f) := by
    intro o ho h1
    have hpre := call_pre hp hE.bump (d := s.depth) (len := s.len) (k := k) (pc := σ.pc) (f := f) hr.frame h10 hd ho h1
    let S : Summary C.p sys :=
      { entry := f, pre := fun st => Pre C.p s.depth s.len st ∧ s.ok st, post := fun st => Post C.p s (s.words st) st, bound := s.bound
        sound := fun st h1 h2 h3 h4 => hE.specs f s hs st h1 h2 h3.1 h3.2 h4 }
    have hbud : Budget (St C.s0 σ.pc k R m) (s.bound + 1) := by
      unfold Budget at hb ⊢
      have := spent (k := k) (N := N) hb (by omega)
      show _ ≤ (C.s0.cu - Int64.ofInt k).toInt
      rw [this]; omega
    obtain ⟨n, t, hn, reach, fr, tpc, r6, r7, r8, r9, r10, cu, post⟩ := S.call (c := St C.s0 σ.pc k R m) hf
      ⟨ht, by have := hp.room; show C.s0.frames.size + 1 < _; omega⟩ ⟨hpre, hok⟩ hbud
    have post : Post C.p s (s.words (enterCall C.p (St C.s0 σ.pc k R m) f)) (enterCall C.p (St C.s0 σ.pc k R m) f) t := post
    have harr := Regs.ofArray_arr post.size
    have ets : t = St C.s0 (σ.pc + 1) (k + n) (Regs.ofArray t.regs) t.mem := by
      have hcu : t.cu = C.s0.cu - Int64.ofInt ((k + n : Nat) : Int) := by rw [cu]; exact sub_ofInt _ _ _
      rw [post.shape]
      simp only [St, harr, enterCall]
      rw [tpc, hcu, fr]
      rfl
    refine ⟨n, t, hn, ?_, fun i h6 hi => ?_, post, hpre⟩
    · rw [← ets]; exact reach
    · have hg : ∀ r : Reg, t.getReg r = (Regs.ofArray t.regs).get r.toNat := by
        intro r
        rw [← Regs.arr_get, harr]; rfl
      have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rw [hg, St_getReg] at r6 r7 r8 r9 r10
      rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  -- what the caller knew and still knows
  have regsOk : ∀ (t : VmState), (∀ i, 6 ≤ i → i ≤ 10 → (Regs.ofArray t.regs).get i = R.get i) → ∀ i u,
      ({ σ with pc := σ.pc + 1, regs := (σ.regs.zipIdx.map fun (t, i) => if i < 6 then none else t) } : Sy).reg i = some u →
      (Regs.ofArray t.regs).get i = u.den ρ := by
    intro t h6 i u hu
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
        rw [h6 i (by omega) (by omega)]
        exact hr.regs i u (by simp only [Sy.reg, hi, Option.getD_some]; exact hu)
  have hlen11 : (σ.regs.zipIdx.map fun (t, i) => if i < 6 then (none : Option T) else t).length = 11 := by simp [hr.len]
  have g10 : (enterCall C.p (St C.s0 σ.pc k R m) f).getReg 10 = C.s0.getReg 10 + bump C.p := by
    show (enterCall C.p (St C.s0 σ.pc k R m) f).regs[10]! = _
    rw [enter_reg _ _ _ hsz, ite_eq_left rfl]
    show R.arr[10]! + _ = _
    rw [Regs.arr_get, h10]
  have g1 : (enterCall C.p (St C.s0 σ.pc k R m) f).getReg 1 = R.get 1 := by
    show (enterCall C.p (St C.s0 σ.pc k R m) f).regs[1]! = _
    rw [enter_reg _ _ _ hsz, ite_eq_right (by decide)]
    exact Regs.arr_get _ _
  have frameOk : ∀ (t : VmState) (o : Nat), o + s.len ≤ 4096 → (s.len = 0 ∨ R.get 1 = C.addr (false, o)) →
      Post C.p s (s.words (enterCall C.p (St C.s0 σ.pc k R m) f)) (enterCall C.p (St C.s0 σ.pc k R m) f) t → Frame C.p C.d C.len C.s0 t.mem := by
    intro t o ho h1 post
    have fr := post.frame
    refine ⟨fun w b hk => ?_, memLayoutEq_trans hr.frame.layout fr.layout, fr.ext, fun b l h => fr.writable b l (hr.frame.writable b l h)⟩
    rw [fr.loads w b (kept_call hp hE.bump g10 hd ho (by rw [g1]; exact h1) hk.2)]
    exact hr.frame.loads w b hk
  -- a cell away from the results is as it was
  have cellOk : ∀ (t : VmState) (o : Nat), o + s.len ≤ 4096 → (s.len = 0 ∨ R.get 1 = C.addr (false, o)) →
      Post C.p s (s.words (enterCall C.p (St C.s0 σ.pc k R m) f)) (enterCall C.p (St C.s0 σ.pc k R m) f) t → ∀ y ∈ σ.cells,
      (s.len = 0 ∨ (y.1.1 != false || decide (y.1.2 + 8 ≤ o) || decide (o + s.len ≤ y.1.2)) = true) →
      C.legal y.1 ∧ t.mem.loadWithCfg C.p.cfg .b8 (C.addr y.1) = some (y.2.den ρ) := by
    intro t o ho h1 post y hy hne
    obtain ⟨hl, hv⟩ := hr.cells y hy
    refine ⟨hl, ?_⟩
    rw [post.frame.loads .b8 (C.addr y.1) ?_]
    · exact hv
    have hlow := hp.low
    have hhigh := hp.high
    have hbump := hE.bump
    have hmul : (s.depth + 1) * (bump C.p).toNat ≤ C.d * (bump C.p).toNat := Nat.mul_le_mul_right _ hd
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have t10 : (C.s0.getReg 10 + bump C.p).toNat = (C.s0.getReg 10).toNat + (bump C.p).toNat := by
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
      obtain ⟨n, t, hn, reach, h6, post, -⟩ := run 0 (by omega) (.inl hl0)
      refine ⟨n, Regs.ofArray t.regs, t.mem, hn, reach, ?_⟩
      have hin := post.inRegs hreg
      rw [hw] at hin
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hin
      have harr := Regs.ofArray_arr post.size
      have hg : ∀ r : Reg, t.getReg r = (Regs.ofArray t.regs).get r.toNat := by
        intro r; rw [← Regs.arr_get, harr]; rfl
      rw [hg, hg] at hin
      have base : Rel C ρ { σ with pc := σ.pc + 1, regs := (σ.regs.zipIdx.map fun (t, i) => if i < 6 then none else t) }
          (Regs.ofArray t.regs) t.mem :=
        ⟨hlen11, regsOk t h6, fun y hy => cellOk t 0 (by omega) (.inl hl0) post y hy (.inl hl0), frameOk t 0 (by omega) (.inl hl0) post⟩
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
    obtain ⟨n, t, hn, reach, h6, post, -⟩ := run co (by omega) (.inr h1)
    refine ⟨n, Regs.ofArray t.regs, t.mem, hn, ?_, ?_⟩
    · have : ∀ (l : List T) (σ : Sy) (c : Bool × Nat), (putAll σ c l).pc = σ.pc := by
        intro l; induction l with
        | nil => intros; rfl
        | cons a l ih => intro σ c; exact (ih _ _).trans rfl
      rw [this]; exact reach
    · refine Rel.putAll out _ false co ⟨hlen11, regsOk t h6, fun y hy => ?_, frameOk t co (by omega) (.inr h1) post⟩ fun i u hu => ?_
      · simp only [Sy.drop, List.mem_filter] at hy
        exact cellOk t co (by omega) (.inr h1) post y hy.1 (.inr (by rw [hl0]; exact hy.2))
      · have hi : i < out.length := (List.getElem?_eq_some_iff.mp hu).1
        refine ⟨by unfold Ctx.legal; simp only [Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
        rw [addr_step, ← h1, ← g1]
        refine post.inMem hreg i _ ?_
        rw [hw, List.getElem?_map, hu]; rfl

/-! ## One instruction -/

theorem lddw {p : VerifiedProgram} {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {d : Reg} {v : UInt64}
    (hf : Fetch p pc (.lddw d v)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (St s pc k R m) = .cont (St s (pc + 2) (k + 1) (R.set d.toNat v) m) := by
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [VmState.setReg, Insn.slots, tick, Regs.arr_set]

theorem jump {p : VerifiedProgram} {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {off : Int16}
    (hf : Fetch p pc (.ja off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (St s pc k R m) = .cont (St s (jumpTargetPc pc off) (k + 1) R m) := by
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [tick]

theorem branchI {p : VerifiedProgram} {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {c : JmpCond} {d : Reg} {off : Int16} {imm : Int32}
    (hf : Fetch p pc (.jcc64Imm c d off imm)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (St s pc k R m) =
      .cont (St s (if evalJcc64 c (R.get d.toNat) (sext32To64 imm) then jumpTargetPc pc off else pc + 1) (k + 1) R m) := by
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [VmState.getReg, Insn.slots, tick, Regs.arr_get]

theorem one {p : VerifiedProgram} {s t : VmState} (h : stepInsn p sys s = .cont t) : Reaches p sys s 1 t :=
  Reaches.cons h (Reaches.refl t)

/-- Where a symbolic step leads. -/
def Leads (sys : SyscallHandler) (C : Ctx) (ρ : Nat → UInt64) (N k : Nat) (σ : Sy) (R : Regs) (m : GuestMem) : Out → Prop
  | .bad => True
  | .trap => k + 1 ≤ N → ∃ t, stepInsn C.p sys (St C.s0 σ.pc k R m) = .halt .divByZeroOrOverflow t
  | .go n τ => k + n ≤ N → ∃ j R' m', j ≤ n ∧ Reaches C.p sys (St C.s0 σ.pc k R m) j (St C.s0 τ.pc (k + j) R' m') ∧ Rel C ρ τ R' m'
  | .fork c t f => k + 1 ≤ N → ∀ τ, τ = (if c.den ρ != 0 then t else f) →
      Reaches C.p sys (St C.s0 σ.pc k R m) 1 (St C.s0 τ.pc (k + 1) R m) ∧ Rel C ρ τ R m

theorem branch_leads {N k : Nat} {σ : Sy} {R : Regs} {m : GuestMem} (hr : Rel C ρ σ R m) {off : Int16} {b : Bool} {c : Option (T × Bool)}
    (hc : ∀ t pol, c = some (t, pol) → b = ((t.den ρ != 0) == pol))
    (hs : k + 1 ≤ N → stepInsn C.p sys (St C.s0 σ.pc k R m) = .cont (St C.s0 (if b then jumpTargetPc σ.pc off else σ.pc + 1) (k + 1) R m)) :
    Leads sys C ρ N k σ R m (branch σ off c) := by
  unfold branch
  split
  · trivial
  · rename_i c pol
    replace hc := hc c pol rfl
    dsimp only
    split
    · rename_i v
      intro hk
      have hs := hs hk
      refine ⟨1, R, m, Nat.le_refl _, ?_, by split <;> exact hr.pc _⟩
      have e : (if (v != 0) = pol then ({ σ with pc := jumpTargetPc σ.pc off } : Sy) else { σ with pc := σ.pc + 1 }).pc =
          if b then jumpTargetPc σ.pc off else σ.pc + 1 := by
        rw [hc]
        show _ = if ((v != 0) == pol) = true then _ else _
        simp only [beq_iff_eq]
        split <;> rfl
      rw [e]; exact one hs
    · split
      · rename_i hp; subst hp
        intro hk τ hτ
        subst hτ
        rw [is_true] at hc
        refine ⟨?_, by split <;> exact hr.pc _⟩
        have hs := hs hk
        rw [hc] at hs
        have := one hs
        split <;> rename_i h <;> simp only [h] at this <;> exact this
      · rename_i hp
        have hp : pol = false := by simpa using hp
        subst hp
        intro hk τ hτ
        subst hτ
        rw [is_false] at hc
        refine ⟨?_, by split <;> exact hr.pc _⟩
        have hs := hs hk
        rw [hc] at hs
        have := one hs
        split <;> rename_i h <;> simp only [h] at this <;> exact this

theorem off_ea (R : Regs) (r : Nat) (off : Int16) {a : T} (ha : R.get r = a.den ρ) :
    (mkAdd a (.k (off16 off))).den ρ = ea (R.get r) off := by
  rw [den_mkAdd, ha]; rfl

theorem trap {s : VmState} {p : VerifiedProgram} {pc k : Nat} {R : Regs} {m : GuestMem} {op : AluOp} {d r : Reg} {b : T}
    (hf : Fetch p pc (.alu64Reg op d r)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) (hF : Holds ρ F) (hb : R.get r.toNat = b.den ρ)
    (ht : traps F op b = true) : ∃ t, stepInsn p sys (St s pc k R m) = .halt .divByZeroOrOverflow t := by
  unfold traps at ht
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  have hz : R.get r.toNat = 0 := by rw [hb]; exact eqz_one hF ht.2
  have he : evalAlu64 p.version op false (R.get d.toNat) (R.get r.toNat) = none := by
    rcases ht.1 with rfl | rfl <;> simp [evalAlu64, hz]
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [VmState.getReg, Regs.arr_get, he]
  exact ⟨_, rfl⟩

theorem exec_leads {e : Env} (hE : EnvOk sys e C) (hp : Pre C.p C.d C.len C.s0) (hB : Base C ρ) (hg : Good e.div ρ) (hF : Holds ρ F)
    {σ : Sy} {R : Regs} {m : GuestMem} {k N : Nat} {i : Insn} (hr : Rel C ρ σ R m) (hf : Fetch C.p σ.pc i) (hb : Budget C.s0 N) :
    Leads sys C ρ N k σ R m (execT e F σ i) := by
  have hl : ∀ {n}, 1 ≤ n → k + n ≤ N → ¬(C.s0.cu - Int64.ofInt k) ≤ 0 := fun h1 h2 => live hb (by omega)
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
        intro hk
        have hev := aluT_sound (ρ := ρ) hg hF (ver := C.p.version) (imm := true) (fun _ => hv) hv'
        have hev : evalAlu64 C.p.version op true (R.get d.toNat) (sext32To64 imm) = some (v.den ρ) := by
          by_cases hm : op = .mov
          · subst hm; exact hev
          · rw [ite_eq_right hm] at ha
            rw [hr.regs _ _ ha]; exact hev
        exact ⟨1, _, _, Nat.le_refl _, one (aluI hf (hl (Nat.le_refl _) hk) hev), hr.set _ (fun u hu => by cases hu; rfl) _⟩
      · trivial
    · trivial
  · -- alu64Reg
    rename_i op d r
    split
    · rename_i hm; subst hm
      intro hk
      exact ⟨1, _, _, Nat.le_refl _, one (aluR (v := R.get r.toNat) hf (hl (Nat.le_refl _) hk) rfl), hr.set _ (fun u hu => hr.regs _ _ hu) _⟩
    · split
      · rename_i a b ha hb'
        split
        · rename_i ht
          intro hk
          exact trap hf (hl (Nat.le_refl _) hk) hF (hr.regs _ _ hb') ht
        split
        · rename_i v hv'
          intro hk
          have hev := aluT_sound (ρ := ρ) hg hF (ver := C.p.version) (imm := false) (fun h => by cases h) hv'
          rw [← hr.regs _ _ ha, ← hr.regs _ _ hb'] at hev
          exact ⟨1, _, _, Nat.le_refl _, one (aluR hf (hl (Nat.le_refl _) hk) hev), hr.set _ (fun u hu => by cases hu; rfl) _⟩
        · trivial
      · trivial
  · -- lddw
    intro hk
    exact ⟨1, _, _, Nat.le_refl _, one (lddw hf (hl (Nat.le_refl _) hk)), hr.set _ (fun u hu => by cases hu; rfl) _⟩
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
            intro hk
            exact ⟨1, _, _, Nat.le_refl _, one (load hf (hl (Nat.le_refl _) hk) hl2), hr.set _ (fun u hu => by cases hu; rfl) _⟩
          | b4 =>
            dsimp only
            split
            · rename_i hs
              intro hk
              have hlow : m.loadWithCfg C.p.cfg .b4 (ea (R.get r.toNat) off) = some (v.den ρ &&& 0xFFFFFFFF) := by
                refine load_low hr.frame.ext ?_ hl2
                have hs : c.1 = false := by simpa using hs
                have hfr := hp.frames 0 (Nat.zero_le _)
                simp only [Nat.zero_mul, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hfr
                obtain ⟨cb, co⟩ := c
                simp only at hs; subst hs
                rw [stackAt_layout hr.frame.layout, pa]
                exact hfr.2 co (by simpa using pl)
              exact ⟨1, _, _, Nat.le_refl _, one (load hf (hl (Nat.le_refl _) hk) hlow),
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
        obtain ⟨m', hm'⟩ := store_some (cfg := C.p.cfg) (m := m) (w := .b8) (a := ea (R.get d.toNat) off) (R.get r.toNat)
          (by rw [pa]; exact hr.frame.writable _ _ (addr_writable hp hlegal))
        have hm2 := hm'
        rw [pa] at hm2
        split
        · rename_i v hv
          intro hk
          rw [hr.regs _ _ hv] at hm2
          exact ⟨1, _, _, Nat.le_refl _, one (store hf (hl (Nat.le_refl _) hk) hm'), (hr.put hp hlegal hm2).pc _⟩
        · intro hk
          exact ⟨1, _, _, Nat.le_refl _, one (store hf (hl (Nat.le_refl _) hk) hm'), (hr.store hp hlegal hm2).pc _⟩
    · trivial
  · -- ja
    intro hk
    exact ⟨1, _, _, Nat.le_refl _, one (jump hf (hl (Nat.le_refl _) hk)), hr.pc _⟩
  · -- jcc64Imm
    split
    · rename_i a ha
      refine branch_leads hr (fun t pol hc => ?_) fun hk => branchI hf (hl (Nat.le_refl _) hk)
      rw [hr.regs _ _ ha]; exact condT_sound hg hF hc
    · trivial
  · -- jcc64Reg
    split
    · rename_i a b ha hb'
      refine branch_leads hr (fun t pol hc => ?_) fun hk => branchR hf (hl (Nat.le_refl _) hk)
      rw [hr.regs _ _ ha, hr.regs _ _ hb']; exact condT_sound hg hF hc
    · trivial
  · -- callImm
    split
    · rename_i f _ s hs
      split
      · trivial
      · rename_i hn
        split
        · rename_i τ hc
          intro hk
          simp only [not_or, Nat.not_le, Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false, ge_iff_le, hE.prog] at hn
          refine call_sound hE hp hB hg hr hf hs hn.1 hn.2.1 ⟨hn.2.2.1, ?_⟩ hc hb hk
          have := hn.2.2.2
          cases h : C.p.insns[f]! <;> simp_all
        · trivial
    · trivial
  · trivial

/-! ## All ways -/

/-- **Every run is one that was explored**: it comes to a return, to a division by zero or to the marked
place, in a state that was checked there. -/
theorem explore_sound {e : Env} (hE : EnvOk sys e C) (hp : Pre C.p C.d C.len C.s0) (hB : Base C ρ) (hg : Good e.div ρ) {N : Nat}
    (hb : Budget C.s0 N) {head : Option Nat} {onExit onHead onTrap : Facts → Sy → Bool} :
    ∀ (fuel : Nat) (start : Bool) (n : Nat) (F : Facts) (σ : Sy), explore e head onExit onHead onTrap fuel start n F σ = true →
    ∀ (R : Regs) (m : GuestMem) (k : Nat), Rel C ρ σ R m → Holds ρ F → k + n ≤ N →
    ∃ j F' σ' R' m', j ≤ n ∧ Reaches C.p sys (St C.s0 σ.pc k R m) j (St C.s0 σ'.pc (k + j) R' m') ∧ Rel C ρ σ' R' m' ∧ Holds ρ F' ∧
      ((head = some σ'.pc ∧ onHead F' σ' = true) ∨ (j + 1 ≤ n ∧ Fetch C.p σ'.pc .exit ∧ onExit F' σ' = true) ∨
        (j + 1 ≤ n ∧ onTrap F' σ' = true ∧ ∃ t, stepInsn C.p sys (St C.s0 σ'.pc (k + j) R' m') = .halt .divByZeroOrOverflow t)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro start n F σ h R m k hr hF hk
    rw [explore] at h
    split at h
    · rename_i hh
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hh
      exact ⟨0, F, σ, R, m, Nat.zero_le _, Reaches.refl _, hr, hF, .inl ⟨hh.2, h⟩⟩
    split at h
    rotate_left
    · cases h
    rename_i hlt
    rw [hE.prog] at hlt h
    split at h
    · rename_i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨0, F, σ, R, m, Nat.zero_le _, Reaches.refl _, hr, hF, .inr (.inl ⟨by omega, ⟨hlt, hi⟩, h.2⟩)⟩
    · rename_i i _ hi
      have hx := exec_leads (k := k) (N := N) hE hp hB hg hF hr ⟨hlt, hi⟩ hb
      split at h
      · cases h
      · rename_i ho
        rw [ho] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨0, F, σ, R, m, Nat.zero_le _, Reaches.refl _, hr, hF, .inr (.inr ⟨by omega, h.2, hx (by omega)⟩)⟩
      · rename_i n' τ ho
        rw [ho] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨j, R', m', hj, reach, hr'⟩ := hx (by omega)
        obtain ⟨j2, F2, σ2, R2, m2, hj2, reach2, hr2, hF2, fin⟩ := ih _ _ _ _ h.2 R' m' (k + j) hr' hF (by omega)
        refine ⟨j + j2, F2, σ2, R2, m2, by omega, ?_, hr2, hF2, ?_⟩
        · rw [← Nat.add_assoc]; exact reach.trans reach2
        · rcases fin with fin | fin | fin
          · exact .inl fin
          · exact .inr (.inl ⟨by omega, fin.2⟩)
          · exact .inr (.inr ⟨by omega, by rw [← Nat.add_assoc]; exact fin.2⟩)
      · rename_i c t f ho
        rw [ho] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hx := hx (by omega) _ rfl
        have next : ∃ F' σ1, σ1 = (if c.den ρ != 0 then t else f) ∧ Holds ρ F' ∧ explore e head onExit onHead onTrap fuel false (n - 1) F' σ1 = true := by
          cases hc : c.den ρ != 0
          · exact ⟨_, _, rfl, hF.cons (c := c) (b := false) hc, h.2⟩
          · exact ⟨_, _, rfl, hF.cons (c := c) (b := true) hc, h.1.2⟩
        obtain ⟨F', σ1, e1, hF', he⟩ := next
        rw [← e1] at hx
        obtain ⟨j2, F2, σ2, R2, m2, hj2, reach2, hr2, hF2, fin⟩ := ih _ _ _ _ he R m (k + 1) hx.2 hF' (by omega)
        refine ⟨1 + j2, F2, σ2, R2, m2, by omega, ?_, hr2, hF2, ?_⟩
        · rw [← Nat.add_assoc]; exact hx.1.trans reach2
        · rcases fin with fin | fin | fin
          · exact .inl fin
          · exact .inr (.inl ⟨by omega, fin.2⟩)
          · exact .inr (.inr ⟨by omega, by rw [← Nat.add_assoc]; exact fin.2⟩)
    · cases h

end Trjitt.Decompile.Udiv128
