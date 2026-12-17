import Trjitt.Lcnf.Sem

/-!
# Proof rules for `evalLcnf`, one per constructor

`Sem rel n env jps code a` says that from fuel `n` on, evaluating `code` in `env` with join
points `jps` does not run out of fuel and gives an outcome related to `a` by `rel`. Here `a`
is a term of the Lean definition that `code` was reflected from, and `rel` says how an
outcome stands for a value of that definition's return type (for a definition returning
`LcnfOutcome` it is equality).

The rules below derive `Sem` for each `LcnfCode` constructor the reflector emits from `Sem`
for its subterms, with the reads of the environment as hypotheses (`evalArgU64 env x = some v`).
`#trjitt_reflect_def` (`Trjitt.Lcnf.ReflectDef`) builds one rule application per emitted
node, so the proof it produces grows with the size of the program; every environment read is
an `Eq.refl` the kernel checks by reducing a lookup in the association-list environment.

A `jpDecl` is evaluated by running its body with the join point on the stack; a jump runs the
join point's body in the declaration's environment extended with the arguments (`sem_jmp`).
The rule for a join point's body is proved once, for an arbitrary argument value, and used at
every jump to it. The equations at the end (`ite_*`, `apply_ite_*`) restate an `if` over the
conditions the reflector branches on as the `if` of the definition.
-/

namespace Trjitt.Lcnf.Bridge

open Trjitt.Sbpf Trjitt.Lcnf

/-- From fuel `n` on, `code` evaluates without running out of fuel to an outcome `o` with
    `rel o a`. -/
def Sem {α : Type} (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)
    (code : LcnfCode) (a : α) : Prop :=
  ∀ fuel, n ≤ fuel → evalLcnf fuel env jps code ≠ .outOfFuel ∧ rel (evalLcnf fuel env jps code) a

variable {α : Type}

/-- More fuel keeps a `Sem` fact. -/
theorem sem_mono (rel : LcnfOutcome → α → Prop) (n m : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)
    (code : LcnfCode) (a : α) (h : n ≤ m) (s : Sem rel n env jps code a) :
    Sem rel m env jps code a :=
  fun fuel hf => s fuel (Nat.le_trans h hf)

/-- Replace the related term by an equal one. -/
theorem sem_of_eq (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)
    (code : LcnfCode) (a b : α) (h : a = b) (s : Sem rel n env jps code a) :
    Sem rel n env jps code b :=
  h ▸ s

/-- Evaluation at fuel `fuel + 1` unfolds one step; this is the form every rule uses. -/
private theorem sem_step (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv)
    (jps : LcnfJpEnv) (code : LcnfCode) (a : α)
    (h : ∀ fuel, n ≤ fuel →
      evalLcnf (fuel + 1) env jps code ≠ .outOfFuel ∧ rel (evalLcnf (fuel + 1) env jps code) a) :
    Sem rel (n + 1) env jps code a := by
  intro fuel hf
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  exact h f (by omega)

theorem sem_ret (rel : LcnfOutcome → α → Prop) (env : LcnfEnv) (jps : LcnfJpEnv)
    (rv tok : LcnfArg) (v : UInt64) (m : GuestMem) (a : α)
    (hv : evalArgU64 env rv = some v) (hm : evalArgMem env tok = some m)
    (h : rel (.ok v m) a) :
    Sem rel 1 env jps (.ret rv tok) a :=
  sem_step rel 0 env jps _ a (fun fuel _ => by
    simp only [evalLcnf, hv, hm]
    exact ⟨fun h => LcnfOutcome.noConfusion h, h⟩)

theorem sem_abort (rel : LcnfOutcome → α → Prop) (env : LcnfEnv) (jps : LcnfJpEnv)
    (c : UInt64) (tok : LcnfArg) (m : GuestMem) (a : α)
    (hm : evalArgMem env tok = some m) (h : rel (.abort c m) a) :
    Sem rel 1 env jps (.abortWith c tok) a :=
  sem_step rel 0 env jps _ a (fun fuel _ => by
    simp only [evalLcnf, hm]
    exact ⟨fun h => LcnfOutcome.noConfusion h, h⟩)

theorem sem_letVal_arg (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv)
    (jps : LcnfJpEnv) (id : Nat) (x : LcnfArg) (body : LcnfCode) (v : UInt64) (a : α)
    (hx : evalArgU64 env x = some v) (s : Sem rel n (env.set id (.u64 v)) jps body a) :
    Sem rel (n + 1) env jps (.letVal ⟨id, .many⟩ (.arg x) body) a :=
  sem_step rel n env jps _ a (fun fuel hf => by
    simp only [evalLcnf, hx]
    exact s fuel hf)

theorem sem_letVal_prim (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv)
    (jps : LcnfJpEnv) (id : Nat) (op : LcnfPrimOp) (l r : LcnfArg) (body : LcnfCode)
    (lv rv res : UInt64) (a : α)
    (hl : evalArgU64 env l = some lv) (hr : evalArgU64 env r = some rv)
    (hop : evalPrimOp op lv rv = some res)
    (s : Sem rel n (env.set id (.u64 res)) jps body a) :
    Sem rel (n + 1) env jps (.letVal ⟨id, .many⟩ (.primOp op l r) body) a :=
  sem_step rel n env jps _ a (fun fuel hf => by
    simp only [evalLcnf, hl, hr, hop]
    exact s fuel hf)

/-- A primitive operation that traps ends the evaluation with `.trap .divByZeroOrOverflow`. -/
theorem sem_letVal_prim_trap (rel : LcnfOutcome → α → Prop) (env : LcnfEnv) (jps : LcnfJpEnv)
    (id : Nat) (op : LcnfPrimOp) (l r : LcnfArg) (body : LcnfCode) (lv rv : UInt64) (a : α)
    (hl : evalArgU64 env l = some lv) (hr : evalArgU64 env r = some rv)
    (hop : evalPrimOp op lv rv = none) (h : rel (.trap .divByZeroOrOverflow) a) :
    Sem rel 1 env jps (.letVal ⟨id, .many⟩ (.primOp op l r) body) a :=
  sem_step rel 0 env jps _ a (fun fuel _ => by
    simp only [evalLcnf, hl, hr, hop]
    exact ⟨fun h => LcnfOutcome.noConfusion h, h⟩)

theorem sem_letVal_erased (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv)
    (jps : LcnfJpEnv) (id : Nat) (body : LcnfCode) (a : α)
    (s : Sem rel n (env.set id .erased) jps body a) :
    Sem rel (n + 1) env jps (.letVal ⟨id, .zero⟩ .erasedProof body) a :=
  sem_step rel n env jps _ a (fun fuel hf => by
    simp only [evalLcnf]
    exact s fuel hf)

/-- A load relates to the `Option.casesOn` of the same load in the definition. `addrL` is the
    address as the definition writes it; `heff` relates it to base plus displacement. -/
theorem sem_load (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)
    (vid tid : Nat) (w : MemWidth) (addr : LcnfArg) (off : Int16) (tok : LcnfArg)
    (body : LcnfCode) (base : UInt64) (m : GuestMem) (addrL : UInt64) (aNone : α)
    (k : UInt64 → α)
    (ha : evalArgU64 env addr = some base) (ht : evalArgMem env tok = some m)
    (heff : effMemAddr base off = addrL) (hnone : rel (.trap .accessViolation) aNone)
    (hsome : ∀ v, Sem rel n ((env.set vid (.u64 v)).set tid (.memTok m)) jps body (k v)) :
    Sem rel (n + 1) env jps (.letMemLoad ⟨vid, .many⟩ ⟨tid, .one⟩ w addr off tok body)
      (Option.casesOn (motive := fun _ => α) (m.load w addrL) aNone k) :=
  sem_step rel n env jps _ _ (fun fuel hf => by
    simp only [evalLcnf, ha, ht, heff, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]
    cases hld : m.load w addrL with
    | none => exact ⟨fun h => LcnfOutcome.noConfusion h, hnone⟩
    | some v => exact hsome v fuel hf)

theorem sem_store (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)
    (tid : Nat) (w : MemWidth) (addr : LcnfArg) (off : Int16) (val tok : LcnfArg)
    (body : LcnfCode) (base v : UInt64) (m : GuestMem) (addrL : UInt64) (aNone : α)
    (k : GuestMem → α)
    (ha : evalArgU64 env addr = some base) (hv : evalArgU64 env val = some v)
    (ht : evalArgMem env tok = some m)
    (heff : effMemAddr base off = addrL) (hnone : rel (.trap .accessViolation) aNone)
    (hsome : ∀ m', Sem rel n (env.set tid (.memTok m')) jps body (k m')) :
    Sem rel (n + 1) env jps (.letMemStore ⟨tid, .one⟩ w addr off val tok body)
      (Option.casesOn (motive := fun _ => α) (m.store w addrL v) aNone k) :=
  sem_step rel n env jps _ _ (fun fuel hf => by
    simp only [evalLcnf, ha, hv, ht, heff, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases hst : m.store w addrL v with
    | none => exact ⟨fun h => LcnfOutcome.noConfusion h, hnone⟩
    | some m' => exact hsome m' fuel hf)

/-- A branch on `cond lv rv` relates to an `if` on any proposition equivalent to it. -/
theorem sem_ifCond (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)
    (c : JmpCond) (l r : LcnfArg) (t e : LcnfCode) (lv rv : UInt64) (P : Prop)
    (inst : Decidable P) (a b : α)
    (hl : evalArgU64 env l = some lv) (hr : evalArgU64 env r = some rv)
    (hc : evalJcc64 c lv rv = true ↔ P)
    (st : Sem rel n env jps t a) (se : Sem rel n env jps e b) :
    Sem rel (n + 1) env jps (.ifCond c l r t e) (@ite α P inst a b) :=
  sem_step rel n env jps _ _ (fun fuel hf => by
    simp only [evalLcnf, hl, hr]
    by_cases hp : P
    · rw [ite_eq_left (hc.mpr hp), ite_eq_left hp]; exact st fuel hf
    · rw [ite_eq_right (fun h => hp (hc.mp h)), ite_eq_right hp]; exact se fuel hf)

/-- The dependent form of `sem_ifCond`, for `if h : P then .. else ..` whose branches use `h`. -/
theorem sem_ifCond_dep (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv)
    (jps : LcnfJpEnv) (c : JmpCond) (l r : LcnfArg) (t e : LcnfCode) (lv rv : UInt64) (P : Prop)
    (inst : Decidable P) (a : P → α) (b : ¬P → α)
    (hl : evalArgU64 env l = some lv) (hr : evalArgU64 env r = some rv)
    (hc : evalJcc64 c lv rv = true ↔ P)
    (st : ∀ h, Sem rel n env jps t (a h)) (se : ∀ h, Sem rel n env jps e (b h)) :
    Sem rel (n + 1) env jps (.ifCond c l r t e) (@dite α P inst a b) :=
  sem_step rel n env jps _ _ (fun fuel hf => by
    simp only [evalLcnf, hl, hr]
    by_cases hp : P
    · rw [ite_eq_left (hc.mpr hp), dite_eq_left hp]; exact st hp fuel hf
    · rw [ite_eq_right (fun h => hp (hc.mp h)), dite_eq_right hp]; exact se hp fuel hf)

theorem sem_jpDecl (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)
    (j : Nat) (ps : List LcnfParam) (K body : LcnfCode) (a : α)
    (s : Sem rel n env ({ jpId := j, params := ps, declEnv := env, jpBody := K, isLoop := false }
      :: jps) body a) :
    Sem rel (n + 1) env jps (.jpDecl j ps K body) a :=
  sem_step rel n env jps _ a (fun fuel hf => by
    simp only [evalLcnf]
    exact s fuel hf)

/-- A jump runs the join point's body in its declaration environment extended with the
    arguments, with the join points that were in scope at the declaration. -/
theorem sem_jmp (rel : LcnfOutcome → α → Prop) (n : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)
    (j : Nat) (args : List LcnfArg) (entry : LcnfJpEntry) (tail : LcnfJpEnv) (env' : LcnfEnv)
    (a : α)
    (hf : findJpWithTail j jps = some (entry, tail)) (hloop : entry.isLoop = false)
    (hb : bindJpParams env entry.declEnv entry.params args = some env')
    (s : Sem rel n env' tail entry.jpBody a) :
    Sem rel (n + 1) env jps (.jmp j args) a :=
  sem_step rel n env jps _ a (fun fuel hfu => by
    simp only [evalLcnf, hf, hb, hloop, Bool.false_eq_true, ↓reduceIte]
    exact s fuel hfu)

/-- The function-level statement: if the body relates to `a` in the initial environment, then
    so does `evalLcnfFun` from fuel `n` on. -/
theorem sem_fun (rel : LcnfOutcome → α → Prop) (f : LcnfFun) (args : List UInt64)
    (mem : GuestMem) (env0 : LcnfEnv) (n fuel : Nat) (a : α)
    (hinit : initFunEnvWithGhost f.params args mem (fun _ => some .erased) = some env0)
    (s : Sem rel n env0 [] f.body a) (hn : n ≤ fuel) :
    evalLcnfFun fuel f args mem ≠ .outOfFuel ∧ rel (evalLcnfFun fuel f args mem) a := by
  unfold evalLcnfFun evalLcnfFunWithGhost
  rw [hinit]
  exact s fuel hn

/-! ### Equations restating the reflector's branches as the definition's `if` -/

theorem ite_inst (P : Prop) (i1 i2 : Decidable P) (a b : α) :
    @ite α P i1 a b = @ite α P i2 a b := by
  cases i1 <;> cases i2 <;> first | rfl | contradiction

theorem dite_inst (P : Prop) (i1 i2 : Decidable P) (a : P → α) (b : ¬P → α) :
    @dite α P i1 a b = @dite α P i2 a b := by
  cases i1 <;> cases i2 <;> first | rfl | contradiction

theorem ite_not (P : Prop) (i1 : Decidable P) (i2 : Decidable ¬P) (a b : α) :
    @ite α P i1 b a = @ite α (¬P) i2 a b := by
  by_cases hp : P
  · rw [@ite_eq_left _ i1 hp, @ite_eq_right _ i2 (fun h => h hp)]
  · rw [@ite_eq_right _ i1 hp, @ite_eq_left _ i2 hp]

theorem dite_not (P : Prop) (i1 : Decidable P) (i2 : Decidable ¬P) (a : ¬P → α)
    (b : ¬¬P → α) :
    @dite α P i1 (fun h => b (fun hn => hn h)) a = @dite α (¬P) i2 a b := by
  by_cases hp : P
  · rw [@dite_eq_left _ i1 hp, @dite_eq_right _ i2 (fun h => h hp)]
  · rw [@dite_eq_right _ i1 hp, @dite_eq_left _ i2 hp]

theorem ite_and (p q : Prop) (ip : Decidable p) (iq : Decidable q) (ipq : Decidable (p ∧ q))
    (a b : α) :
    @ite α p ip (@ite α q iq a b) b = @ite α (p ∧ q) ipq a b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ite_or (p q : Prop) (ip : Decidable p) (iq : Decidable q) (ipq : Decidable (p ∨ q))
    (a b : α) :
    @ite α p ip a (@ite α q iq a b) = @ite α (p ∨ q) ipq a b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ite_decide (P : Prop) (i0 ip : Decidable P) (i2 : Decidable (@decide P i0 = true))
    (a b : α) :
    @ite α P ip a b = @ite α (@decide P i0 = true) i2 a b := by
  by_cases hp : P
  · rw [@ite_eq_left _ ip hp, @ite_eq_left _ i2 (@decide_eq_true P i0 hp)]
  · rw [@ite_eq_right _ ip hp, @ite_eq_right _ i2 (fun h => hp (@of_decide_eq_true P i0 h))]

theorem ite_bnot (x : Bool) (i1 : Decidable (x = true)) (i2 : Decidable ((!x) = true))
    (a b : α) :
    @ite α (x = true) i1 b a = @ite α ((!x) = true) i2 a b := by
  cases x <;> simp

theorem ite_band (x y : Bool) (i1 : Decidable (x = true)) (i2 : Decidable (y = true))
    (i3 : Decidable ((x && y) = true)) (a b : α) :
    @ite α (x = true) i1 (@ite α (y = true) i2 a b) b = @ite α ((x && y) = true) i3 a b := by
  cases x <;> cases y <;> simp

theorem ite_bor (x y : Bool) (i1 : Decidable (x = true)) (i2 : Decidable (y = true))
    (i3 : Decidable ((x || y) = true)) (a b : α) :
    @ite α (x = true) i1 a (@ite α (y = true) i2 a b) = @ite α ((x || y) = true) i3 a b := by
  cases x <;> cases y <;> simp

theorem ite_eq_false (x : Bool) (i1 : Decidable (x = true)) (i2 : Decidable (x = false))
    (a b : α) :
    @ite α (x = true) i1 b a = @ite α (x = false) i2 a b := by
  cases x <;> simp

theorem ite_true_eq (x : Bool) (i1 : Decidable (x = true)) (i2 : Decidable (true = x))
    (a b : α) :
    @ite α (x = true) i1 a b = @ite α (true = x) i2 a b := by
  cases x <;> simp

theorem ite_false_eq (x : Bool) (i1 : Decidable (x = true)) (i2 : Decidable (false = x))
    (a b : α) :
    @ite α (x = true) i1 b a = @ite α (false = x) i2 a b := by
  cases x <;> simp

theorem ite_lit_true (i : Decidable (true = true)) (a b : α) : a = @ite α (true = true) i a b := by
  simp

theorem ite_lit_false (i : Decidable (false = true)) (a b : α) :
    b = @ite α (false = true) i a b := by
  simp

theorem ite_cond (x : Bool) (i : Decidable (x = true)) (a b : α) :
    @ite α (x = true) i a b = cond x a b := by
  cases x <;> simp

theorem ite_boolCasesOn (x : Bool) (i : Decidable (x = true)) (a b : α) :
    @ite α (x = true) i a b = Bool.casesOn (motive := fun _ => α) x b a := by
  cases x <;> simp

/-! ### Equations for a branch that joins with a value -/

theorem apply_ite_val (G : UInt64 → α) (P : Prop) (i1 i2 : Decidable P) (w1 w2 : UInt64) :
    @ite α P i1 (G w1) (G w2) = G (@ite UInt64 P i2 w1 w2) := by
  by_cases hp : P
  · rw [@ite_eq_left _ i1 hp, @ite_eq_left _ i2 hp]
  · rw [@ite_eq_right _ i1 hp, @ite_eq_right _ i2 hp]

theorem apply_dite_val (G : UInt64 → α) (P : Prop) (i1 i2 : Decidable P) (w1 : P → UInt64)
    (w2 : ¬P → UInt64) :
    @dite α P i1 (fun h => G (w1 h)) (fun h => G (w2 h)) = G (@dite UInt64 P i2 w1 w2) := by
  by_cases hp : P
  · rw [@dite_eq_left _ i1 hp, @dite_eq_left _ i2 hp]
  · rw [@dite_eq_right _ i1 hp, @dite_eq_right _ i2 hp]

theorem apply_cond_val (G : UInt64 → α) (x : Bool) (i : Decidable (x = true)) (w1 w2 : UInt64) :
    @ite α (x = true) i (G w1) (G w2) = G (cond x w1 w2) := by
  cases x <;> simp

theorem apply_boolCasesOn_val (G : UInt64 → α) (x : Bool) (i : Decidable (x = true))
    (w1 w2 : UInt64) :
    @ite α (x = true) i (G w1) (G w2) = G (Bool.casesOn (motive := fun _ => UInt64) x w2 w1) := by
  cases x <;> simp

/-! ### Comparisons as propositions and as `Bool`s -/

/-- `0` or `1` for a `Bool`: the value the reflector keeps for a `Bool` in a register. -/
def b2u (b : Bool) : UInt64 := if b = true then 1 else 0

theorem jcc_eq_iff (a b : UInt64) : evalJcc64 .eq a b = true ↔ a = b := by simp [evalJcc64]
theorem jcc_ne_iff (a b : UInt64) : evalJcc64 .ne a b = true ↔ a ≠ b := by simp [evalJcc64]
theorem jcc_lt_iff (a b : UInt64) : evalJcc64 .lt a b = true ↔ a < b := by simp [evalJcc64]
theorem jcc_le_iff (a b : UInt64) : evalJcc64 .le a b = true ↔ a ≤ b := by simp [evalJcc64]
theorem jcc_gt_iff (a b : UInt64) : evalJcc64 .gt a b = true ↔ a > b := by simp [evalJcc64]
theorem jcc_ge_iff (a b : UInt64) : evalJcc64 .ge a b = true ↔ a ≥ b := by simp [evalJcc64]
theorem jcc_set_iff (a b : UInt64) : evalJcc64 .set a b = true ↔ (a &&& b) ≠ 0 := by
  simp [evalJcc64]

theorem jcc_ne_b2u (x : Bool) : evalJcc64 .ne (b2u x) 0 = true ↔ x = true := by
  cases x <;> decide

/-- The `{0, 1}` value of a comparison primitive is `b2u` of the comparison. -/
theorem evalPrimOp_cmp_b2u (op : LcnfPrimOp) (c : JmpCond) (h : primOpToCmp? op = some c)
    (a b : UInt64) (x : Bool) (hx : evalJcc64 c a b = x) :
    evalPrimOp op a b = some (b2u x) := by
  rw [evalPrimOp_eq_cmp h, hx]; rfl

theorem jcc_eq_decide (a b : UInt64) (i : Decidable (a = b)) :
    evalJcc64 .eq a b = @decide (a = b) i :=
  Bool.eq_iff_iff.mpr (by simp [evalJcc64])
theorem jcc_ne_decide (a b : UInt64) (i : Decidable (a ≠ b)) :
    evalJcc64 .ne a b = @decide (a ≠ b) i :=
  Bool.eq_iff_iff.mpr (by simp [evalJcc64])
theorem jcc_lt_decide (a b : UInt64) (i : Decidable (a < b)) :
    evalJcc64 .lt a b = @decide (a < b) i :=
  Bool.eq_iff_iff.mpr (by simp [evalJcc64])
theorem jcc_le_decide (a b : UInt64) (i : Decidable (a ≤ b)) :
    evalJcc64 .le a b = @decide (a ≤ b) i :=
  Bool.eq_iff_iff.mpr (by simp [evalJcc64])
theorem jcc_gt_decide (a b : UInt64) (i : Decidable (a > b)) :
    evalJcc64 .gt a b = @decide (a > b) i :=
  Bool.eq_iff_iff.mpr (by simp [evalJcc64])
theorem jcc_ge_decide (a b : UInt64) (i : Decidable (a ≥ b)) :
    evalJcc64 .ge a b = @decide (a ≥ b) i :=
  Bool.eq_iff_iff.mpr (by simp [evalJcc64])

theorem b2u_xor1 (x : Bool) : evalPrimOp .xor64 (b2u x) 1 = some (b2u (!x)) := by
  cases x <;> decide

theorem b2u_and (x y : Bool) : evalPrimOp .and64 (b2u x) (b2u y) = some (b2u (x && y)) := by
  cases x <;> cases y <;> decide

theorem b2u_or (x y : Bool) : evalPrimOp .or64 (b2u x) (b2u y) = some (b2u (x || y)) := by
  cases x <;> cases y <;> decide

theorem shl_mask (a b : UInt64) : evalPrimOp .shl64 a b = some (a <<< b) := by
  have : a <<< (b &&& 63) = a <<< b := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have hmod : (b.toNat &&& 63) % 64 = b.toNat % 64 := by
      have hpow : (63 : Nat) = 2 ^ 6 - 1 := by decide
      rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
      simp
    simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and, BitVec.toNat_umod,
      BitVec.toNat_shiftLeft, BitVec.toNat_and, hmod]
  simp [evalPrimOp, this]

theorem shr_mask (a b : UInt64) : evalPrimOp .shr64 a b = some (a >>> b) := by
  have : a >>> (b &&& 63) = a >>> b := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have hmod : (b.toNat &&& 63) % 64 = b.toNat % 64 := by
      have hpow : (63 : Nat) = 2 ^ 6 - 1 := by decide
      rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
      simp
    simp [UInt64.toBitVec_shiftRight, UInt64.toBitVec_and, BitVec.toNat_umod,
      BitVec.toNat_ushiftRight, BitVec.toNat_and, hmod]
  simp [evalPrimOp, this]

/-! ### Displacements -/

theorem effMemAddr_zero (base : UInt64) : effMemAddr base 0 = base := by
  have h0 : Int64.toUInt64 (Int64.ofInt (0 : Int16).toInt) = 0 := by decide
  rw [effMemAddr, h0]
  simp

theorem effMemAddr_ofNat (base : UInt64) (n : Nat) (hn : (n < 32768 : Bool) = true) :
    effMemAddr base (OfNat.ofNat n) = base + OfNat.ofNat n := by
  have hn' : n < 32768 := of_decide_eq_true hn
  rw [effMemAddr]
  congr 1
  have htoInt : (OfNat.ofNat n : Int16).toInt = (n : Int) := by
    rw [Int16.toInt_ofNat]
    have hsz : (Int16.size : Nat) = 65536 := rfl
    rw [hsz, Int.bmod_def]
    omega
  rw [htoInt]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [Int64.ofInt]

theorem effMemAddr_neg_ofNat (base : UInt64) (n : Nat) (hn : (n ≤ 32768 : Bool) = true) :
    effMemAddr base (-(OfNat.ofNat n)) = base - OfNat.ofNat n := by
  have hn' : n ≤ 32768 := of_decide_eq_true hn
  rw [effMemAddr]
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_eq_add_neg]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have htoInt : (-(OfNat.ofNat n : Int16)).toInt = -(n : Int) := by
    by_cases h0 : n = 0
    · subst h0; decide
    · by_cases hmax : n = 32768
      · subst hmax; decide
      · rw [Int16.toInt_neg, Int16.toInt_ofNat]
        have hsz : (Int16.size : Nat) = 65536 := rfl
        rw [hsz, Int.bmod_def, Int.bmod_def]
        omega
  rw [htoInt]
  by_cases h0 : n = 0
  · subst h0; decide
  · have hmod : ((-(n : Int)) % (18446744073709551616 : Int)).toNat = 18446744073709551616 - n := by
      have hrew : (-(n : Int)) = -1 * (18446744073709551616 : Int) + (18446744073709551616 - n : Int) := by omega
      rw [hrew, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hlhs : (Int64.ofInt (-(n : Int))).toUInt64.toBitVec.toNat =
        ((-(n : Int)) % (18446744073709551616 : Int)).toNat := by
      simp [Int64.ofInt]
    have hrhs : (-(OfNat.ofNat n : UInt64).toBitVec).toNat = (18446744073709551616 - n) % 18446744073709551616 := by
      rw [BitVec.toNat_neg]
      have : (OfNat.ofNat n : UInt64).toBitVec.toNat = n := by
        change n % 18446744073709551616 = n; omega
      rw [this]
    rw [hlhs, hrhs, hmod]
    omega

#trjitt_verify_axioms Trjitt.Lcnf.Bridge.sem_ret
#trjitt_verify_axioms Trjitt.Lcnf.Bridge.sem_load
#trjitt_verify_axioms Trjitt.Lcnf.Bridge.sem_store
#trjitt_verify_axioms Trjitt.Lcnf.Bridge.sem_ifCond
#trjitt_verify_axioms Trjitt.Lcnf.Bridge.sem_ifCond_dep
#trjitt_verify_axioms Trjitt.Lcnf.Bridge.sem_jmp
#trjitt_verify_axioms Trjitt.Lcnf.Bridge.sem_fun
#trjitt_verify_axioms Trjitt.Lcnf.Bridge.shl_mask
#trjitt_verify_axioms Trjitt.Lcnf.Bridge.effMemAddr_neg_ofNat

end Trjitt.Lcnf.Bridge
