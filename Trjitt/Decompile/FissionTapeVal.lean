import Trjitt.Decompile.FissionTapeExec
import Trjitt.Decompile.SymStep

/-!
# What the table's values are

A `World` is one run: the accounts' memory it starts from, the tape's raw values on it, and a value
for every node of a table that agrees with the nodes (`Ok`). `Spec E x P`: what `x` returns
satisfies `P` in every world that fits the table `x` leaves. The simplifying constructors give the
value of the operation they stand for (`mkBin_spec`, `mkUn_spec`).
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
set_option linter.unusedSimpArgs false

structure World where
  Ps : Array Prog
  T : Array UInt64
  M : Mem
  V : Nat → UInt64
  /-- The accounts' memory as the instruction at hand found it. -/
  M1 : Mem

def Atom.val (E : World) : Atom → UInt64
  | .k c => c
  | .v n => E.V n

theorem Atom.val_k (E : World) (c : UInt64) : (Atom.k c).val E = c := rfl

def roBase (P : Prog) : UInt64 := if P.p.version = .v3 then 0 else P.roVaddr

def Node.val (E : World) : Node → UInt64
  | .raw i => E.T.getD i 0
  | .load w a => readM E.M a w
  | .loadx w a d => readM E.M (atx a (d.val E)) w
  | .un op a => op.eval (a.val E)
  | .bin op a b => op.eval (a.val E) (b.val E)
  | .ro p w a =>
    match E.Ps[p]? with
    | some P => readInput P.ro w (a.val E - roBase P).toNat
    | none => 0

def Ok (E : World) (t : Tab) : Prop := ∀ (i : Nat) (n : Node), t.nodes[i]? = some n → E.V i = n.val E

theorem Ok.le {E : World} {t t' : Tab} (h : Ok E t') (l : t.Le t') : Ok E t := fun i n e => h i n (l i n e)

theorem Ok.get {E : World} {t : Tab} (h : Ok E t) {x : Atom} {n : Node} (g : t.get x = some n) :
    x.val E = n.val E := by
  cases x with
  | k v => cases g
  | v i => exact h i n g

/-- What `x` returns satisfies `P` wherever the table it leaves holds. -/
def Spec {α : Type} (E : World) (x : TM α) (P : α → Prop) : Prop :=
  ∀ (t : Tab) (a : α) (t' : Tab), x.run t = .ok (a, t') → Ok E t' → P a

section
variable {α β : Type} {E : World}

theorem Spec.pure {a : α} {P : α → Prop} (h : P a) : Spec E (Pure.pure a) P := by
  intro t b t' e _
  cases e
  exact h

theorem Spec.fail {e : String} {P : α → Prop} : Spec E (FissionCert.fail e) P := by
  intro t b t' h _
  cases h

theorem Spec.bind {x : TM α} {f : α → TM β} {P : α → Prop} {Q : β → Prop} (hx : Spec E x P)
    (hf : ∀ a, P a → Spec E (f a) Q) : Spec E (x >>= f) Q := by
  intro t b t' h ok
  change (match x.run t with | .ok (a, t1) => (f a).run t1 | .error e => .error e) = _ at h
  cases hr : x.run t with
  | error e => simp [hr] at h
  | ok r =>
    simp only [hr] at h
    exact hf r.1 (hx t r.1 r.2 hr (ok.le ((f r.1).mono h))) r.2 b t' h ok

theorem Spec.map {x : TM α} {f : α → β} {P : β → Prop} (hx : Spec E x fun a => P (f a)) :
    Spec E (f <$> x) P := Spec.bind hx fun _ h => Spec.pure h

theorem Spec.mono {x : TM α} {P Q : α → Prop} (hx : Spec E x P) (h : ∀ a, P a → Q a) : Spec E x Q :=
  fun t a t' e ok => h a (hx t a t' e ok)

theorem Spec.table : Spec E FissionCert.table (Ok E) := by
  intro t b t' h ok
  cases h
  exact ok

theorem Spec.except {x : Except String α} {P : α → Prop} (h : ∀ a, x = .ok a → P a) :
    Spec E (ofExcept x) P := by
  cases x with
  | ok a => exact Spec.pure (h a rfl)
  | error e => exact Spec.fail

theorem Spec.pick {c : Bool} {x y : TM α} {P : α → Prop} (hx : c = true → Spec E x P)
    (hy : c = false → Spec E y P) : Spec E (FissionCert.pick c x y) P := by
  cases c with
  | true => exact hx rfl
  | false => exact hy rfl

theorem Spec.ensure {p : Prop} [Decidable p] {e : String} {P : Unit → Prop} (h : p → P ()) :
    Spec E (FissionCert.ensure p e) P := by
  unfold FissionCert.ensure
  split
  · rename_i hp; exact Spec.pure (h hp)
  · exact Spec.fail

/-- `ensure`, and then the rest. -/
theorem Spec.guard {p : Prop} [Decidable p] {e : String} {f : TM β} {Q : β → Prop} (h : p → Spec E f Q) :
    Spec E (FissionCert.ensure p e >>= fun _ => f) Q :=
  Spec.bind (P := fun _ => p) (Spec.ensure id) fun _ hp => h hp

theorem Spec.trivial {x : TM α} : Spec E x fun _ => True := fun _ _ _ _ _ => True.intro

end

theorem Spec.ite {E : World} {α : Type} {c : Prop} [Decidable c] {x y : TM α} {P : α → Prop} (h1 : c → Spec E x P) (h2 : ¬c → Spec E y P) :
    Spec E (if c then x else y) P := by split; exact h1 ‹_›; exact h2 ‹_›

theorem push_spec {E : World} (n : Node) : Spec E (push n) fun a => a.val E = n.val E := by
  intro t a t' h ok
  cases h
  exact ok t.nodes.size n (by simp)

theorem node_spec {E : World} (n : Node) : Spec E (node n) fun a => a.val E = n.val E := by
  refine Spec.bind Spec.table fun t ok => ?_
  split
  · split
    · rename_i i _ h
      exact Spec.pure (ok i n h)
    · exact push_spec n
  · exact push_spec n

/-! ## The identities -/

theorem bit_le (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

theorem and_le_one {a b : UInt64} (h : a = 0 ∨ a = 1) : a &&& b = 0 ∨ a &&& b = 1 := by
  rcases h with rfl | rfl
  · simp
  · rw [UInt64.and_comm]
    have : b &&& 1 = b % 2 := by
      apply UInt64.toNat.inj
      simp [UInt64.toNat_and, Nat.and_one_is_mod, UInt64.toNat_mod]
    rw [this]
    have h2 : (b % 2).toNat < 2 := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
    rcases (by omega : (b % 2).toNat = 0 ∨ (b % 2).toNat = 1) with h | h
    · exact .inl (UInt64.toNat.inj h)
    · exact .inr (UInt64.toNat.inj h)

theorem isBool_sound {E : World} {t : Tab} (ok : Ok E t) : ∀ (d : Nat) (x : Atom), isBool t d x = true →
    x.val E = 0 ∨ x.val E = 1 := by
  have const : ∀ v : UInt64, v ≤ 1 → v = 0 ∨ v = 1 := fun v h => by
    have h' : v.toNat ≤ 1 := UInt64.le_iff_toNat_le.mp h
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with e | e
    · exact .inl (UInt64.toNat.inj e)
    · exact .inr (UInt64.toNat.inj e)
  intro d
  induction d with
  | zero =>
    intro x h
    cases x with
    | k v => exact const v (by simpa [isBool] using h)
    | v n => simp [isBool] at h
  | succ d ih =>
    intro x h
    cases x with
    | k v => exact const v (by simpa [isBool] using h)
    | v n =>
      simp only [isBool] at h
      split at h
      · rename_i op a b hg
        rw [ok.get hg]
        simp only [Node.val]
        split at h
        all_goals first
          | exact bit_le _
          | cases h; done
          | skip
        · rw [Bool.or_eq_true] at h
          rcases h with h | h
          · exact and_le_one (ih _ h)
          · simp only [BinOp.eval]
            rw [UInt64.and_comm]
            exact and_le_one (ih _ h)
        all_goals
          rw [Bool.and_eq_true] at h
          rcases ih _ h.1 with e | e <;> rcases ih _ h.2 with g | g <;> simp [BinOp.eval, e, g]
      · cases h

theorem comm_eval {op : BinOp} (h : op.comm = true) (a b : UInt64) : op.eval a b = op.eval b a := by
  cases op <;> simp [BinOp.comm] at h
  · exact UInt64.add_comm a b
  · exact UInt64.mul_comm a b
  · exact UInt64.or_comm a b
  · exact UInt64.and_comm a b
  · exact UInt64.xor_comm a b
  · simp only [BinOp.eval]; congr 1; exact Bool.beq_comm
  · simp only [BinOp.eval, bne]; congr 2; exact Bool.beq_comm
  · simp only [BinOp.eval]; rw [UInt64.and_comm]

theorem cmp8_self (a : UInt64) : ∀ n i, cmp8From a a i n = 0
  | 0, _ => rfl
  | n + 1, i => by simp [cmp8From, cmp8_self a n (i + 1)]

theorem simpSame_sound {E : World} {op : BinOp} {x r : Atom} (h : simpSame op x = some r) :
    r.val E = op.eval (x.val E) (x.val E) := by
  cases op <;> simp only [simpSame, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Atom.val, BinOp.eval, bit, evalJcc64, cmp8_self]

theorem allOnes_le (a : UInt64) : a ≤ 0xFFFFFFFFFFFFFFFF := by
  rw [UInt64.le_iff_toNat_le]
  have := a.toNat_lt
  change a.toNat ≤ 18446744073709551615
  omega

theorem and_allOnes (a : UInt64) : a &&& 0xFFFFFFFFFFFFFFFF = a := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and]
  change a.toNat &&& (2 ^ 64 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt a.toNat_lt

theorem simpRight_sound {E : World} {op : BinOp} {x r : Atom} {c : UInt64}
    (h : simpRight op x c = some r) : r.val E = op.eval (x.val E) c := by
  cases op <;> simp only [simpRight, reduceCtorEq] at h
  case sar =>
    split at h <;> cases h
    rename_i e
    simp [BinOp.eval, arsh64, e]
  all_goals
    repeat' split at h
    all_goals cases h
    all_goals rename_i e
    all_goals first
      | subst e; simp [Atom.val, BinOp.eval, bit, allOnes_le, and_allOnes]; done
      | simp [Atom.val, BinOp.eval, bit, e]; done

theorem simpLeft_sound {E : World} {op : BinOp} {r y : Atom} {c : UInt64}
    (h : simpLeft op c = some r) : r.val E = op.eval c (y.val E) := by
  generalize y.val E = w
  cases op <;> simp only [simpLeft, reduceCtorEq] at h
  all_goals
    split at h <;> cases h
    rename_i e
    subst e
    simp only [Atom.val, BinOp.eval, bit]
  · have : ¬ (0xFFFFFFFFFFFFFFFF : UInt64) < w := UInt64.not_lt.mpr (allOnes_le _)
    simp [this]
  · simp

theorem simpBool_sound {E : World} {op : BinOp} {x r : Atom} {c : UInt64}
    (hx : x.val E = 0 ∨ x.val E = 1) (h : simpBool op x c = some r) :
    r.val E = op.eval (x.val E) c := by
  cases op <;> simp only [simpBool, reduceCtorEq] at h
  · cases h
    split
    · rename_i e
      change (0 : UInt64) = x.val E &&& c
      rcases hx with g | g
      · simp [g]
      · rw [g, UInt64.and_comm, e]
    · rename_i e
      rcases hx with g | g
      · simp [BinOp.eval, g]
      · simp only [BinOp.eval, g]
        rw [UInt64.and_comm]
        rcases and_le_one (a := 1) (b := c) (.inr rfl) with q | q
        · rw [UInt64.and_comm] at q; exact absurd q e
        · rw [UInt64.and_comm]; exact q.symm
  · split at h <;> cases h
    rename_i e
    subst e
    rcases hx with g | g <;> simp [BinOp.eval, g, bit]
  · split at h <;> cases h
    rename_i e
    subst e
    rcases hx with g | g <;> simp [BinOp.eval, g, bit]

theorem not_lt_bit (a b : UInt64) : bit (a ≤ b) = 0 ↔ b < a := by
  by_cases h : a ≤ b
  · simp [bit, h, UInt64.not_lt.mpr h]
  · simp [bit, h, UInt64.not_le.mp h]

/-- The other comparison, on operands in the order `s` says, is 1 less this one. -/
theorem negate_eval {o o' : BinOp} {s : Bool} (h : o.negate = some (o', s)) (a b : UInt64) :
    (bit (o.eval a b == 0) = if s then o'.eval b a else o'.eval a b) ∧
      (bit (o.eval a b != 1) = if s then o'.eval b a else o'.eval a b) := by
  cases o <;> simp only [BinOp.negate, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · by_cases e : a = b <;> simp [BinOp.eval, bit, e]
  · by_cases e : a = b <;> simp [BinOp.eval, bit, e]
  · by_cases e : a < b
    · simp [BinOp.eval, bit, e, UInt64.not_le.mpr e]
    · simp [BinOp.eval, bit, e, UInt64.not_lt.mp e]
  · by_cases e : a ≤ b
    · simp [BinOp.eval, bit, e, UInt64.not_lt.mpr e]
    · simp [BinOp.eval, bit, e, UInt64.not_le.mp e]
  · by_cases e : Int64.ofUInt64 a < Int64.ofUInt64 b
    · simp only [BinOp.eval, bit, evalJcc64, e, Int64.not_le.mpr e]; simp
    · simp only [BinOp.eval, bit, evalJcc64, e, Int64.not_lt.mp e]; simp
  · by_cases e : Int64.ofUInt64 a ≤ Int64.ofUInt64 b
    · simp only [BinOp.eval, bit, evalJcc64, e, Int64.not_lt.mpr e]; simp
    · simp only [BinOp.eval, bit, evalJcc64, e, Int64.not_le.mp e]; simp

theorem sub_zero_iff (a b : UInt64) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa using this
  · rintro rfl; simp

theorem xor_zero_iff (a b : UInt64) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [UInt64.xor_assoc] using this
  · rintro rfl; exact UInt64.xor_self

theorem beq_congr {a b c d : UInt64} (h : a = b ↔ c = d) : (a == b) = (c == d) := by
  by_cases e : a = b
  · simp [e, h.mp e]
  · have g : ¬ c = d := fun q => e (h.mpr q)
    rw [beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr g]

theorem rewriteCmp_sound {E : World} {t : Tab} (ok : Ok E t) {op o : BinOp} {x a b : Atom} {c : UInt64}
    (h : rewriteCmp t op x c = some (o, a, b)) :
    o.eval (a.val E) (b.val E) = op.eval (x.val E) c := by
  unfold rewriteCmp at h
  split at h
  · rename_i o1 a1 b1 hg
    rw [ok.get hg]
    simp only [Node.val]
    split at h
    · rename_i hc
      split at h
      · rename_i o' hn
        cases h
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (negate_eval hn _ _).1.symm
        · exact (negate_eval hn _ _).2.symm
      · rename_i o' hn
        cases h
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (negate_eval hn _ _).1.symm
        · exact (negate_eval hn _ _).2.symm
      · split at h
        · rename_i hs
          cases h
          obtain ⟨rfl, hs⟩ := hs
          have c0 : c = 0 := by
            rcases hc with ⟨_, e⟩ | ⟨e, _⟩
            · exact e
            · cases e
          subst c0
          rcases hs with rfl | rfl
          · simp only [BinOp.eval]; rw [beq_congr (sub_zero_iff _ _)]
          · simp only [BinOp.eval]; rw [beq_congr (xor_zero_iff _ _)]
        · cases h
    · split at h
      · rename_i hs
        cases h
        obtain ⟨rfl, rfl, hs⟩ := hs
        rcases hs with rfl | rfl
        · simp only [BinOp.eval, bne]; rw [beq_congr (sub_zero_iff _ _)]
        · simp only [BinOp.eval, bne]; rw [beq_congr (xor_zero_iff _ _)]
      · cases h
  · cases h

theorem shl32_shr32 (a : UInt64) : (a <<< (32 &&& 63)) >>> (32 &&& 63) = a.toUInt32.toUInt64 := by
  apply UInt64.toNat.inj
  have h : ((32 : UInt64) &&& 63) = 32 := by decide
  rw [h, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
  simp only [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  have h2 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h2, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := a.toNat_lt
  omega

theorem zextOf_sound {E : World} {t : Tab} (ok : Ok E t) {op : BinOp} {x a : Atom} {c : UInt64}
    (h : zextOf t op x c = some a) : UnOp.zext32.eval (a.val E) = op.eval (x.val E) c := by
  unfold zextOf at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    split at h
    · rename_i a' s hg
      split at h
      · rename_i e
        cases h
        subst e
        rw [ok.get hg]
        exact (shl32_shr32 _).symm
      · cases h
    · cases h
  · cases h

theorem mkBinN_spec {E : World} {again : BinOp → Atom → Atom → TM Atom}
    (ha : ∀ o a b, Spec E (again o a b) fun r => r.val E = o.eval (a.val E) (b.val E))
    (op : BinOp) (x y : Atom) :
    Spec E (mkBinN again op x y) fun r => r.val E = op.eval (x.val E) (y.val E) := by
  unfold mkBinN
  refine Spec.bind Spec.table fun t ok => ?_
  split
  · rename_i r h
    split at h
    · rename_i e
      subst e
      exact Spec.pure (simpSame_sound h)
    · cases h
  · split
    · split
      · rename_i h
        exact Spec.pure (simpLeft_sound h)
      · exact node_spec _
    · split
      · rename_i h
        exact Spec.pure (simpRight_sound h)
      · split
        · rename_i h
          split at h
          · rename_i hb
            exact Spec.pure (simpBool_sound (isBool_sound ok _ _ hb) h)
          · cases h
        · split
          · rename_i h
            split
            · rename_i hb
              refine Spec.pure (Eq.trans ?_ (zextOf_sound ok h))
              rcases isBool_sound ok _ _ hb with e | e <;> simp [e, UnOp.eval]
            · exact (node_spec _).mono fun r hr => hr.trans (zextOf_sound ok h)
          · split
            · rename_i h
              exact (ha _ _ _).mono fun r hr => hr.trans (rewriteCmp_sound ok h)
            · exact node_spec _
    · exact node_spec _

theorem mkBinC_spec {E : World} {again : BinOp → Atom → Atom → TM Atom}
    (ha : ∀ o a b, Spec E (again o a b) fun r => r.val E = o.eval (a.val E) (b.val E))
    (op : BinOp) (x y : Atom) :
    Spec E (mkBinC again op x y) fun r => r.val E = op.eval (x.val E) (y.val E) := by
  cases x with
  | k a =>
    cases y with
    | k b => exact Spec.pure rfl
    | v m =>
      change Spec E (if op.comm = true then mkBinN again op (.v m) (.k a) else mkBinN again op (.k a) (.v m)) _
      split
      · rename_i hc
        exact (mkBinN_spec ha op _ _).mono fun r hr => hr.trans (comm_eval hc _ _)
      · exact mkBinN_spec ha op _ _
  | v n => exact mkBinN_spec ha op _ _

theorem mkBin_spec {E : World} : ∀ (d : Nat) (op : BinOp) (x y : Atom),
    Spec E (mkBin d op x y) fun r => r.val E = op.eval (x.val E) (y.val E)
  | 0 => mkBinC_spec fun o a b => node_spec (.bin o a b)
  | d + 1 => mkBinC_spec (mkBin_spec d)

theorem bin_spec {E : World} (op : BinOp) (x y : Atom) :
    Spec E (bin op x y) fun r => r.val E = op.eval (x.val E) (y.val E) := mkBin_spec 4 op x y

theorem mkUn_spec {E : World} (op : UnOp) (x : Atom) :
    Spec E (mkUn op x) fun r => r.val E = op.eval (x.val E) := by
  unfold mkUn
  refine Spec.bind Spec.table fun t ok => ?_
  split
  · exact Spec.pure rfl
  · split
    · rename_i h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hb⟩ := h
      refine Spec.pure ?_
      rcases isBool_sound ok _ _ hb with e | e <;> simp [e, UnOp.eval]
    · exact node_spec _

end Trjitt.Decompile.FissionCert
