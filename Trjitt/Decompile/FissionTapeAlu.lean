import Trjitt.Decompile.FissionTapeMem

/-!
# Facts, arithmetic and conditions

What the tape's guards say (`FactsOk`) decides what the checker takes from them, and the checker's
arithmetic is the machine's (`alu_spec`, `endian_spec`, `cond_spec`).
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Facts -/

structure FactsOk (E : World) (f : Facts) : Prop where
  truth : ∀ (n : Nat) (b : Bool), f.truth[n]? = some b → (E.V n != 0) = b
  eqc : ∀ (n : Nat) (c : UInt64), f.eqc[n]? = some c → E.V n = c

theorem bit_ne (b : Bool) : (bit b != 0) = b := by cases b <;> rfl

theorem stripZero_sound {E : World} {t : Tab} (ok : Ok E t) : ∀ (d : Nat) (x : Atom) (p : Bool),
    ((x.val E != 0) == p) = (((stripZero t d x p).1.val E != 0) == (stripZero t d x p).2) := by
  intro d
  induction d with
  | zero => intro x p; rfl
  | succ d ih =>
    intro x p
    unfold stripZero
    split
    · rename_i a c hg
      split
      · rename_i h0
        subst h0
        rw [← ih a p, ok.get hg]
        simp only [Node.val, BinOp.eval, Atom.val_k, bit_ne]
      · rfl
    · rename_i a c hg
      split
      · rename_i h0
        subst h0
        rw [← ih a (!p), ok.get hg]
        simp only [Node.val, BinOp.eval, Atom.val_k, bit_ne, bne]
        cases (a.val E == 0) <;> cases p <;> rfl
      · rfl
    · rfl

theorem Facts.decide_sound {E : World} {f : Facts} (hf : FactsOk E f) {t : Tab} (ok : Ok E t) {x : Atom} {b : Bool}
    (h : f.decide t x = some b) : (x.val E != 0) = b := by
  have hs := stripZero_sound ok 8 x true
  unfold Facts.decide at h
  split at h
  · rename_i v p e
    rw [e] at hs
    cases h
    simpa [Atom.val_k] using hs
  · rename_i n p e
    rw [e] at hs
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h
    have := hf.truth n q hq
    rw [show (Atom.v n).val E = E.V n from rfl, this] at hs
    simpa using hs

theorem Facts.value_sound {E : World} {f : Facts} (hf : FactsOk E f) {t : Tab} (ok : Ok E t) {x : Atom} {v : UInt64}
    (h : f.value t x = some v) : x.val E = v := by
  unfold Facts.value at h
  split at h
  · cases h; rfl
  · rename_i n
    split at h
    · rename_i c hc
      cases h
      exact hf.eqc n _ hc
    · split at h
      · rename_i hd
        cases h
        simpa using Facts.decide_sound hf ok hd
      · rename_i hd
        split at h
        · rename_i hb
          cases h
          have h1 := Facts.decide_sound hf ok hd
          rcases isBool_sound ok _ _ hb with e | e
          · rw [e] at h1; cases h1
          · exact e
        · cases h
      · cases h

/-! ## Arithmetic -/

theorem neverFaults_sound {ver : Version} {w32 imm : Bool} {op : AluOp} {x y : UInt64} (h : neverFaults w32 op = true) :
    ∃ u, (if w32 then evalAlu32 ver op imm x y else evalAlu64 ver op imm x y) = some u := by
  cases w32 <;> cases op <;> first | (exact absurd h (by decide)) | (simp only [evalAlu32, evalAlu64, Bool.false_eq_true, if_false, if_true]; split <;> exact ⟨_, rfl⟩) | exact ⟨_, rfl⟩

theorem toInt64_zero {b : UInt64} (h : b ≠ 0) : ((Int64.ofUInt64 b).toInt == 0) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have : Int64.ofUInt64 b = 0 := Int64.toInt_inj.mp (e.trans (by rfl))
  exact h (congrArg Int64.toUInt64 this)

theorem toInt32_zero {b : UInt32} (h : b ≠ 0) : ((Int32.ofUInt32 b).toInt == 0) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have : Int32.ofUInt32 b = 0 := Int32.toInt_inj.mp (e.trans (by rfl))
  exact h (congrArg Int32.toUInt32 this)

theorem zext_toUInt32 (a : UInt64) : a.toUInt32.toUInt64.toUInt32 = a.toUInt32 := UInt32.toUInt32_toUInt64 _

theorem toUInt32_eq_zero {a : UInt64} (h : a.toUInt32.toUInt64 ≠ 0) : a.toUInt32 ≠ 0 := fun e => h (by rw [e]; rfl)

theorem divGuard_spec {E : World} {X : XEnv} (hf : FactsOk E X.facts) (w32 : Bool) (op : AluOp) (a b : Atom) :
    Spec E (divGuard X w32 op a b) fun _ =>
      (if w32 then (b.val E).toUInt32 ≠ 0 else b.val E ≠ 0) ∧
      (isSigned op = true →
        if w32 then ¬((a.val E).toUInt32 = 0x80000000 ∧ (b.val E).toUInt32 = 0xFFFFFFFF)
        else ¬(a.val E = 0x8000000000000000 ∧ b.val E = 0xFFFFFFFFFFFFFFFF)) := by
  have ext : ∀ x : Atom, Spec E (pick w32 (mkUn .zext32 x) (pure x)) fun y =>
      y.val E = if w32 then (x.val E).toUInt32.toUInt64 else x.val E := fun x => by
    refine Spec.pick (fun h => ?_) (fun h => ?_)
    · subst h
      exact (mkUn_spec _ _).mono fun y hy => by rw [hy]; rfl
    · subst h
      exact Spec.pure rfl
  unfold divGuard
  refine Spec.bind (ext a) fun a' ha => Spec.bind (ext b) fun b' hb => Spec.bind Spec.table fun t ok =>
    Spec.guard fun hd => ?_
  have hb0 := Facts.decide_sound hf ok hd
  have nz : if w32 then (b.val E).toUInt32 ≠ 0 else b.val E ≠ 0 := by
    cases w32
    · simp only [Bool.false_eq_true, if_false] at hb ⊢
      rw [← hb]
      simpa using hb0
    · simp only [if_true] at hb ⊢
      apply toUInt32_eq_zero
      rw [← hb]
      simpa using hb0
  split
  · refine Spec.bind (bin_spec _ _ _) fun x hx => Spec.bind (bin_spec _ _ _) fun y hy =>
      Spec.bind (bin_spec _ _ _) fun z hz => Spec.bind Spec.table fun t ok => Spec.ensure fun hd => ?_
    have h0 := Facts.decide_sound hf ok hd
    refine ⟨nz, fun _ => ?_⟩
    rw [hz, hx, hy, ha, hb] at h0
    cases w32
    · simp only [Bool.false_eq_true, if_false] at h0 ⊢
      rintro ⟨e1, e2⟩
      rw [e1, e2] at h0
      simp [BinOp.eval, Atom.val_k, bit] at h0
    · simp only [if_true] at h0 ⊢
      rintro ⟨e1, e2⟩
      rw [e1, e2] at h0
      simp [BinOp.eval, Atom.val_k, bit] at h0
  · rename_i hs
    exact Spec.pure ⟨nz, fun h => absurd h hs⟩

theorem ext32_spec {E : World} (v2 : Bool) (x : Atom) : Spec E (ext32 v2 x) fun r =>
    r.val E = if v2 then (x.val E).toUInt32.toUInt64 else sext32To64 (Int32.ofUInt32 (x.val E).toUInt32) := by
  refine (mkUn_spec _ _).mono fun r hr => ?_
  rw [hr]
  cases v2 <;> rfl

theorem alu64_spec {E : World} {X : XEnv} (hf : FactsOk E X.facts) (ver : Version) (imm : Bool) (op : AluOp) (a b : Atom) :
    Spec E (alu64 X ver imm op a b) fun r => evalAlu64 ver op imm (a.val E) (b.val E) = some (r.val E) := by
  have by_bin : ∀ (o : BinOp) (x y : Atom), evalAlu64 ver op imm (a.val E) (b.val E) = some (o.eval (x.val E) (y.val E)) →
      Spec E (bin o x y) fun r => evalAlu64 ver op imm (a.val E) (b.val E) = some (r.val E) := fun o x y h =>
    (bin_spec o x y).mono fun r hr => by rw [h, hr]
  have divs : ∀ (h : isDiv op = true), Spec E (do
      let b ← divImm (imm && ver.enablePqr && !isSigned op) b
      divGuard X false op a b
      bin (match op with | .div => .div | .mod => .mod | .sdiv => .sdiv | _ => .smod) a b)
      fun r => evalAlu64 ver op imm (a.val E) (b.val E) = some (r.val E) := fun h => by
    have hb : Spec E (divImm (imm && ver.enablePqr && !isSigned op) b) fun b' =>
        b'.val E = if (imm && ver.enablePqr && !isSigned op) = true then zext32 (b.val E) else b.val E := by
      unfold divImm
      split
      · rename_i e; rw [e]; exact Spec.pure rfl
      · exact Spec.fail
      · rename_i e; rw [e]; exact Spec.pure rfl
    refine Spec.bind hb fun b' hb' => Spec.bind (divGuard_spec hf false op a b') fun _ hg => ?_
    obtain ⟨h0, h1⟩ := hg
    simp only [Bool.false_eq_true, if_false] at h0 h1
    refine (bin_spec _ _ _).mono fun r hr => ?_
    rw [hr]
    have hz : (b'.val E == 0) = false := by simpa using h0
    cases op <;> simp only [isDiv, Bool.false_eq_true] at h
    · simp only [isSigned, Bool.not_false, Bool.and_true] at hb'
      simp only [BinOp.eval, evalAlu64, Bool.false_and, Bool.false_eq_true, if_false, hz, Option.getD_some]
      rw [← hb', hz]
      rfl
    · simp only [isSigned, Bool.not_false, Bool.and_true] at hb'
      simp only [BinOp.eval, evalAlu64, Bool.false_and, Bool.false_eq_true, if_false, hz, Option.getD_some]
      rw [← hb', hz]
      rfl
    · simp only [isSigned, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false] at hb'
      have h1 := h1 rfl
      simp only [BinOp.eval, evalAlu64]
      rw [← hb']
      have : ∃ v, sdiv64Checked (a.val E) (b'.val E) = some v := by
        unfold sdiv64Checked
        simp only [toInt64_zero h0, Bool.false_eq_true, if_false]
        split
        · rename_i e; exact absurd (by simpa using e) h1
        · exact ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := this
      rw [hv]; rfl
    · simp only [isSigned, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false] at hb'
      have h1 := h1 rfl
      simp only [BinOp.eval, evalAlu64]
      rw [← hb']
      have : ∃ v, smod64Checked (a.val E) (b'.val E) = some v := by
        unfold smod64Checked
        simp only [toInt64_zero h0, Bool.false_eq_true, if_false]
        split
        · rename_i e; exact absurd (by simpa using e) h1
        · exact ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := this
      rw [hv]; rfl
  unfold alu64
  split
  · exact Spec.pure rfl
  · exact by_bin _ _ _ rfl
  · split
    · rename_i h; exact by_bin _ _ _ (by simp only [evalAlu64, h, if_true]; rfl)
    · rename_i h; exact by_bin _ _ _ (by simp only [evalAlu64, h, if_false]; rfl)
  · exact by_bin _ _ _ rfl
  · exact by_bin _ _ _ rfl
  · exact by_bin _ _ _ rfl
  · exact by_bin _ _ _ rfl
  · exact by_bin _ _ _ rfl
  · exact by_bin _ _ _ rfl
  · exact by_bin _ _ _ rfl
  · exact (mkUn_spec _ _).mono fun r hr => by rw [hr]; rfl
  · split
    · exact by_bin _ _ _ rfl
    · exact Spec.fail
  · split
    · exact by_bin _ _ _ rfl
    · exact Spec.fail
    · exact by_bin _ _ _ rfl
  · exact by_bin _ _ _ rfl
  · exact divs rfl
  · exact divs rfl
  · exact divs rfl
  · exact divs rfl

theorem alu32_spec {E : World} {X : XEnv} (hf : FactsOk E X.facts) (ver : Version) (imm : Bool) (op : AluOp) (a b : Atom) :
    Spec E (alu32 X ver imm op a b) fun r => evalAlu32 ver op imm (a.val E) (b.val E) = some (r.val E) := by
  have low : ∀ (o : BinOp) (f : UInt32 → UInt32 → UInt32),
      (∀ x y : UInt64, (o.eval x y).toUInt32 = f x.toUInt32 y.toUInt32) →
      (evalAlu32 ver op imm (a.val E) (b.val E) = some (f (a.val E).toUInt32 (b.val E).toUInt32).toUInt64) →
      Spec E (bin o a b >>= mkUn .zext32) fun r => evalAlu32 ver op imm (a.val E) (b.val E) = some (r.val E) :=
    fun o f h1 h2 => Spec.bind (bin_spec _ _ _) fun x hx => (mkUn_spec _ _).mono fun r hr => by
      rw [h2, hr, hx]
      simp only [UnOp.eval, h1]
  have sext : ∀ (v2 : Bool) (x : TM Atom) (v : UInt32), Spec E x (fun r => (r.val E).toUInt32 = v) →
      (evalAlu32 ver op imm (a.val E) (b.val E) = some (if v2 then v.toUInt64 else sext32To64 (Int32.ofUInt32 v))) →
      Spec E (x >>= ext32 v2) fun r => evalAlu32 ver op imm (a.val E) (b.val E) = some (r.val E) :=
    fun v2 x v h1 h2 => Spec.bind h1 fun y hy => (ext32_spec _ _).mono fun r hr => by rw [h2, hr, hy]
  have direct : ∀ (o : BinOp), evalAlu32 ver op imm (a.val E) (b.val E) = some (o.eval (a.val E) (b.val E)) →
      Spec E (bin o a b) fun r => evalAlu32 ver op imm (a.val E) (b.val E) = some (r.val E) := fun o h =>
    (bin_spec o a b).mono fun r hr => by rw [h, hr]
  have divs : ∀ (h : isDiv op = true), Spec E (do
      divGuard X true op a b
      bin (match op with | .div => .div32 | .mod => .mod32 | .sdiv => .sdiv32 | _ => .smod32) a b)
      fun r => evalAlu32 ver op imm (a.val E) (b.val E) = some (r.val E) := fun h => by
    refine Spec.bind (divGuard_spec hf true op a b) fun _ hg => ?_
    obtain ⟨h0, h1⟩ := hg
    simp only [if_true] at h0 h1
    refine (bin_spec _ _ _).mono fun r hr => ?_
    rw [hr]
    have hz : ((b.val E).toUInt32 == 0) = false := by simpa using h0
    cases op <;> simp only [isDiv, Bool.false_eq_true] at h
    · simp only [BinOp.eval, evalAlu32, hz, Bool.false_eq_true, if_false, Option.getD_some]
    · simp only [BinOp.eval, evalAlu32, hz, Bool.false_eq_true, if_false, Option.getD_some]
    · have h1 := h1 rfl
      simp only [BinOp.eval, evalAlu32]
      have : ∃ v, sdiv32Checked (a.val E).toUInt32 (b.val E).toUInt32 = some v := by
        unfold sdiv32Checked
        simp only [toInt32_zero h0, Bool.false_eq_true, if_false]
        split
        · rename_i e; exact absurd (by simpa using e) h1
        · exact ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := this
      rw [hv]; rfl
    · have h1 := h1 rfl
      simp only [BinOp.eval, evalAlu32]
      have : ∃ v, smod32Checked (a.val E).toUInt32 (b.val E).toUInt32 = some v := by
        unfold smod32Checked
        simp only [toInt32_zero h0, Bool.false_eq_true, if_false]
        split
        · rename_i e; exact absurd (by simpa using e) h1
        · exact ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := this
      rw [hv]; rfl
  unfold alu32
  split
  · exact sext _ _ ((a.val E).toUInt32 + (b.val E).toUInt32)
      ((bin_spec _ _ _).mono fun r hr => by rw [hr]; exact UInt64.toUInt32_add _ _) rfl
  · exact sext _ _ (if imm && ver.swapSubImm then (b.val E).toUInt32 - (a.val E).toUInt32 else (a.val E).toUInt32 - (b.val E).toUInt32)
      (Spec.pick (fun h => (bin_spec _ _ _).mono fun r hr => by rw [hr, h]; exact UInt64.toUInt32_sub _ _)
        (fun h => (bin_spec _ _ _).mono fun r hr => by rw [hr, h]; exact UInt64.toUInt32_sub _ _)) rfl
  · refine sext _ _ ((a.val E).toUInt32 * (b.val E).toUInt32)
      ((bin_spec _ _ _).mono fun r hr => by rw [hr]; exact UInt64.toUInt32_mul _ _) ?_
    simp only [evalAlu32]
    cases ver.enablePqr <;> cases ver.explicitSignExt <;> rfl
  · exact low .or (· ||| ·) (fun x y => UInt64.toUInt32_or x y) rfl
  · exact low .and (· &&& ·) (fun x y => UInt64.toUInt32_and x y) rfl
  · exact low .xor (· ^^^ ·) (fun x y => UInt64.toUInt32_xor x y) rfl
  · refine (mkUn_spec _ _).mono fun r hr => ?_
    rw [hr]
    simp only [evalAlu32]
    cases imm <;> cases ver.explicitSignExt <;> rfl
  · refine Spec.bind (mkUn_spec _ _) fun x hx => (mkUn_spec _ _).mono fun r hr => ?_
    rw [hr, hx]
    simp only [evalAlu32, UnOp.eval]
    rw [UInt64.toUInt32_sub]
    rfl
  · exact direct _ rfl
  · exact direct _ rfl
  · exact direct _ rfl
  · exact divs rfl
  · exact divs rfl
  · exact divs rfl
  · exact divs rfl
  · exact Spec.fail
  · exact Spec.fail
  · exact Spec.fail

theorem alu_spec {E : World} {X : XEnv} (hf : FactsOk E X.facts) (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : Atom) :
    Spec E (alu X ver w32 imm op a b) fun r =>
      (if w32 then evalAlu32 ver op imm (a.val E) (b.val E) else evalAlu64 ver op imm (a.val E) (b.val E)) = some (r.val E) := by
  unfold alu
  split
  · split
    · rename_i h; exact Spec.pure h
    · exact Spec.fail
  · cases w32
    · exact alu64_spec hf ver imm op a b
    · exact alu32_spec hf ver imm op a b

theorem endian_spec {E : World} (k : EndianKind) (a : Atom) :
    Spec E (endian k a) fun r => r.val E = evalEndian k (a.val E) := by
  cases k
  · exact bin_spec _ _ _
  · refine (mkUn_spec _ _).mono fun r hr => ?_
    rw [hr]
    simp only [UnOp.eval, evalEndian]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and]
    change (a.val E).toUInt32.toUInt64.toNat = (a.val E).toNat &&& (2 ^ 32 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod]
    simp
  · exact Spec.pure rfl
  · exact mkUn_spec _ _
  · exact mkUn_spec _ _
  · exact mkUn_spec _ _

/-! ## Conditions -/

/-- `sext32To64` and `Int32` order. -/
theorem sext_lt (a b : UInt32) : (Int64.ofUInt64 (sext32To64 (Int32.ofUInt32 a)) < Int64.ofUInt64 (sext32To64 (Int32.ofUInt32 b)))
    ↔ Int32.ofUInt32 a < Int32.ofUInt32 b := by
  have e : ∀ x : Int32, (Int64.ofUInt64 (sext32To64 x)).toInt = x.toInt := fun x => by
    have h1 := x.toInt_lt
    have h2 := x.le_toInt
    change (Int64.ofInt x.toInt).toInt = x.toInt
    exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  rw [Int64.lt_iff_toInt_lt, Int32.lt_iff_toInt_lt, e, e]

theorem sext_le (a b : UInt32) : (Int64.ofUInt64 (sext32To64 (Int32.ofUInt32 a)) ≤ Int64.ofUInt64 (sext32To64 (Int32.ofUInt32 b)))
    ↔ Int32.ofUInt32 a ≤ Int32.ofUInt32 b := by
  rw [← Int64.not_lt, ← Int32.not_lt, sext_lt]

theorem zext_and (a b : UInt32) : (a.toUInt64 &&& b.toUInt64 != 0) = (a &&& b != 0) := by
  rw [← UInt32.toUInt64_and]
  simp only [bne]
  congr 1

theorem cond_spec {E : World} (w32 : Bool) (c : JmpCond) (a b : Atom) :
    Spec E (cond w32 c a b) fun r =>
      r.val E = bit (if w32 then evalJcc32 c (a.val E) (b.val E) else evalJcc64 c (a.val E) (b.val E)) := by
  have ext : ∀ (g : Bool) (x : Atom), Spec E (pick w32 (mkUn (if g then .sext32 else .zext32) x) (pure x)) fun y =>
      y.val E = if w32 then (if g then sext32To64 (Int32.ofUInt32 (x.val E).toUInt32) else (x.val E).toUInt32.toUInt64) else x.val E :=
    fun g x => by
      refine Spec.pick (fun h => ?_) (fun h => ?_)
      · subst h
        exact (mkUn_spec _ _).mono fun y hy => by rw [hy]; cases g <;> rfl
      · subst h
        exact Spec.pure rfl
  unfold cond
  refine Spec.bind (ext _ a) fun a' ha => Spec.bind (ext _ b) fun b' hb => ?_
  cases w32
  · simp only [Bool.false_eq_true, if_false] at ha hb ⊢
    rw [← ha, ← hb]
    cases c <;> exact (bin_spec _ _ _).mono fun r hr => by rw [hr]; rfl
  · simp only [if_true] at ha hb ⊢
    generalize a.val E = x at *
    generalize b.val E = y at *
    cases c <;> refine (bin_spec _ _ _).mono fun r hr => ?_ <;> rw [hr, ha, hb] <;>
      simp only [condSigned, Bool.false_eq_true, if_false, if_true, BinOp.eval, evalJcc32, evalJcc64] <;> first
        | exact congrArg bit (decide_eq_decide.mpr UInt32.toUInt64_inj)
        | exact congrArg (fun b => bit !b) (decide_eq_decide.mpr UInt32.toUInt64_inj)
        | exact congrArg bit (decide_eq_decide.mpr UInt32.toUInt64_lt)
        | exact congrArg bit (decide_eq_decide.mpr UInt32.toUInt64_le)
        | exact congrArg bit (zext_and _ _)
        | exact congrArg bit (decide_eq_decide.mpr (sext_lt _ _))
        | exact congrArg bit (decide_eq_decide.mpr (sext_le _ _))

end Trjitt.Decompile.FissionCert
