import Lean
import Trjitt.AxiomGate

/-!
Arithmetic normal form for fixed-width words. Words become `toNat` atoms, so
that `omega` sees one linear problem over naturals. Disjoint bit fields are
turned into sums: `x ||| y` is `x + y` once some power of two divides `x` and
bounds `y`. Each such step is justified by `omega` on the two side conditions,
so the rewrite never fires on overlapping fields.

The simp sets are local to the tactics. Definitions that should be unfolded
first are tagged `trjitt_bv_unfold` where they are defined.
-/

/-- Definitions the word normalizer unfolds before it converts to naturals. -/
register_simp_attr trjitt_bv_unfold

namespace Trjitt.Tactics.BvArith

open Lean Meta Elab Tactic

theorem boolNat (c : Bool) : c.toNat = if c then 1 else 0 := by cases c <;> rfl

-- The append lemma is indexed by a sum of widths. Simplifying that sum first
-- prevents it from matching the concrete width in a subsequent rewrite.
theorem join64 (x y : BitVec 64) :
    (x ++ y : BitVec 128).toNat = x.toNat * 2^64 + y.toNat :=
  BitVec.toNat_append_eq_mul_add x y

theorem wrapAdd {w : Nat} (a b : BitVec w) :
    (a + b).toNat = if a.toNat + b.toNat < 2^w then a.toNat + b.toNat
      else a.toNat + b.toNat - 2^w := by
  split
  · exact BitVec.toNat_add_of_lt ‹_›
  · rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem wrapSub {w : Nat} (a b : BitVec w) :
    (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat
      else 2^w - (b.toNat - a.toNat) := by
  split
  · exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr ‹_›)
  · exact BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr (by omega))

theorem singleMask (x k : Nat) :
    x &&& 2^k = if 2^k ≤ x % 2^(k+1) then 2^k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst i
    have he : (x % 2^(k+1)).testBit k = x.testBit k := by simp
    rw [← he]
    split
    · rename_i h
      simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
        (Nat.mod_lt _ (Nat.two_pow_pos _))]
    · rename_i h
      simp [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]
  · split <;> simp [h]

/-! ## Disjoint bit fields -/

/-- Two naturals without a common bit add without carries. -/
theorem or_eq_add_of_and_eq_zero {a b : Nat} (h : a &&& b = 0) : a ||| b = a + b := by
  have hlt : a + b < 2 ^ (a + b + 1) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have ha : a % 2 ^ (a + b + 1) = a :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right a b) hlt)
  have hb : b % 2 ^ (a + b + 1) = b :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left b a) hlt)
  have key := BitVec.add_eq_or_of_and_eq_zero (BitVec.ofNat (a + b + 1) a)
    (BitVec.ofNat (a + b + 1) b) (by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha, hb, h]
      rfl)
  have key := congrArg BitVec.toNat key
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ha, hb, Nat.mod_eq_of_lt hlt] at key
  exact key.symm

theorem xor_eq_add_of_and_eq_zero {a b : Nat} (h : a &&& b = 0) : a ^^^ b = a + b := by
  rw [← or_eq_add_of_and_eq_zero h]
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (Nat.testBit · i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at hi
  rw [Nat.testBit_xor, Nat.testBit_or]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- A multiple of `2^k` and a value below `2^k` share no bit. The modulus is
passed as a literal `m` so that the side conditions are linear for `omega`. -/
theorem andDisjoint {x y m : Nat} (k : Nat) (hm : m = 2^k) (hx : x % m = 0) (hy : y < m) :
    x &&& y = 0 := by
  subst hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < k
  · have hxi : x.testBit i = false := by
      have := Nat.testBit_mod_two_pow x k i
      rw [hx, Nat.zero_testBit] at this
      simpa [hi] using this.symm
    rw [hxi, Bool.false_and]
  · have hyi : y.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hyi, Bool.and_false]

theorem orDisjoint {x y m : Nat} (k : Nat) (hm : m = 2^k) (hx : x % m = 0) (hy : y < m) :
    x ||| y = x + y :=
  or_eq_add_of_and_eq_zero (andDisjoint k hm hx hy)

theorem orDisjoint' {x y m : Nat} (k : Nat) (hm : m = 2^k) (hy : y % m = 0) (hx : x < m) :
    x ||| y = x + y := by
  rw [Nat.or_comm, Nat.add_comm]; exact orDisjoint k hm hy hx

theorem xorDisjoint {x y m : Nat} (k : Nat) (hm : m = 2^k) (hx : x % m = 0) (hy : y < m) :
    x ^^^ y = x + y :=
  xor_eq_add_of_and_eq_zero (andDisjoint k hm hx hy)

theorem xorDisjoint' {x y m : Nat} (k : Nat) (hm : m = 2^k) (hy : y % m = 0) (hx : x < m) :
    x ^^^ y = x + y := by
  rw [Nat.xor_comm, Nat.add_comm]; exact xorDisjoint k hm hy hx

theorem andDisjoint' {x y m : Nat} (k : Nat) (hm : m = 2^k) (hy : y % m = 0) (hx : x < m) :
    x &&& y = 0 := by
  rw [Nat.and_comm]; exact andDisjoint k hm hy hx

/-- A contiguous field mask selects `w` bits starting at bit `k`. -/
theorem andFieldMask (x k w : Nat) :
    x &&& ((2^w - 1) * 2^k) = x / 2^k % 2^w * 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hk : k ≤ i
  · have : k + (i - k) = i := by omega
    simp [hk, Bool.and_comm]
  · simp [hk]

/-- The literal form used by the mask simproc: `p = 2^k`, `q = 2^w`. -/
theorem andFieldMaskLit (x : Nat) {p q m : Nat} (k w : Nat) (hp : p = 2^k) (hq : q = 2^w)
    (hm : m = (q - 1) * p) : x &&& m = x / p % q * p := by
  subst hp hq hm; exact andFieldMask x k w

theorem modModDvd (x a b : Nat) (h : a % b = 0) : x % a % b = x % b :=
  Nat.mod_mod_of_dvd x (Nat.dvd_of_mod_eq_zero h)

theorem modModLe (x a b : Nat) (ha : Nat.ble 1 a = true) (h : Nat.ble a b = true) :
    x % a % b = x % a :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt x (Nat.le_of_ble_eq_true ha))
    (Nat.le_of_ble_eq_true h))

/-! ### Packing and extraction, for a shift that is not a literal -/

theorem pack (a b k : Nat) (hb : b < 2^k) : a <<< k ||| b = a * 2^k + b := by
  rw [Nat.shiftLeft_eq]
  exact orDisjoint k rfl (Nat.mul_mod_left _ _) hb

theorem pack' (a b k : Nat) (hb : b < 2^k) : b ||| a <<< k = a * 2^k + b := by
  rw [Nat.or_comm]; exact pack a b k hb

theorem pack3 (a b c k₁ k₂ : Nat) (hk : k₂ ≤ k₁) (hb : b < 2^(k₁ - k₂)) (hc : c < 2^k₂) :
    a <<< k₁ ||| b <<< k₂ ||| c = a * 2^k₁ + b * 2^k₂ + c := by
  have hbk : b * 2^k₂ < 2^k₁ := by
    have : 2^k₁ = 2^(k₁ - k₂) * 2^k₂ := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
  have hin : a <<< k₁ ||| b <<< k₂ = a * 2^k₁ + b * 2^k₂ := by
    rw [Nat.shiftLeft_eq b]; exact pack a _ k₁ hbk
  rw [hin]
  refine orDisjoint k₂ rfl ?_ hc
  have : 2^k₁ = 2^(k₁ - k₂) * 2^k₂ := by rw [← Nat.pow_add]; congr 1; omega
  rw [this, ← Nat.mul_assoc, ← Nat.add_mul]
  exact Nat.mul_mod_left _ _

theorem packHi (a b k : Nat) (hb : b < 2^k) : (a <<< k ||| b) >>> k = a := by
  rw [pack a b k hb, Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hb, Nat.zero_add]

theorem packLo (a b k : Nat) (hb : b < 2^k) : (a <<< k ||| b) &&& (2^k - 1) = b := by
  rw [pack a b k hb, Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hb]

theorem field (x k w : Nat) : (x >>> k) &&& (2^w - 1) = x / 2^k % 2^w := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-! ### The same facts for machine words -/

theorem bvOr_eq_add {w : Nat} (a b : BitVec w) (h : a &&& b = 0#w) : a ||| b = a + b :=
  (BitVec.add_eq_or_of_and_eq_zero a b h).symm

theorem bvPack_toNat {w : Nat} (a b : BitVec w) (k : Nat)
    (ha : a.toNat * 2^k < 2^w) (hb : b.toNat < 2^k) :
    (a <<< k ||| b).toNat = a.toNat * 2^k + b.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha]
  exact orDisjoint k rfl (Nat.mul_mod_left _ _) hb

theorem bvPackHi {w : Nat} (a b : BitVec w) (k : Nat)
    (ha : a.toNat * 2^k < 2^w) (hb : b.toNat < 2^k) : (a <<< k ||| b) >>> k = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bvPack_toNat a b k ha hb, Nat.shiftRight_eq_div_pow, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.zero_add]

theorem bvPackLo {w : Nat} (a b : BitVec w) (k : Nat) (hk : k ≤ w)
    (ha : a.toNat * 2^k < 2^w) (hb : b.toNat < 2^k) :
    (a <<< k ||| b) &&& BitVec.ofNat w (2^k - 1) = b := by
  apply BitVec.eq_of_toNat_eq
  have hmask : (2^k - 1) % 2^w = 2^k - 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) (by decide))
      (Nat.pow_le_pow_right (by decide) hk))
  rw [BitVec.toNat_and, bvPack_toNat a b k ha hb, BitVec.toNat_ofNat, hmask,
    Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem bvField_toNat {w : Nat} (x : BitVec w) (k n : Nat) (hn : n ≤ w) :
    ((x >>> k) &&& BitVec.ofNat w (2^n - 1)).toNat = x.toNat / 2^k % 2^n := by
  have hmask : (2^n - 1) % 2^w = 2^n - 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos n) (by decide))
      (Nat.pow_le_pow_right (by decide) hn))
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hmask]
  exact field x.toNat k n

/-! ## Simprocs -/

/-- A literal mask on either side of `&&&`: a low field becomes a remainder,
a single bit a comparison, and a shifted field a quotient and remainder.
The guessed exponents are checked by kernel conversion against the mask. -/
simproc_decl natMask ((_ : Nat) &&& (_ : Nat)) := fun e => do
  let lhs := e.appFn!.appArg!
  let rhs := e.appArg!
  let lit (t : Expr) : MetaM (Option Nat) := do
    if t.hasFVar || t.hasMVar then return none
    getNatValue? (← whnf t)
  let (x, m, swapped) ← match ← lit rhs with
    | some m => pure (lhs, m, false)
    | none => match ← lit lhs with
      | some m => pure (rhs, m, true)
      | none => return .continue
  let mask := mkNatLit m
  let k := (m+1).log2
  -- The largest power of two dividing `m` gives the position of the field.
  let lowBit := if m == 0 then 0 else (Nat.gcd m (2 ^ m.log2)).log2
  let w := ((m >>> lowBit) + 1).log2
  let pf ← if m+1 == 2^k then
      mkAppM ``Nat.and_two_pow_sub_one_eq_mod #[x, mkNatLit k]
    else if m == 2^m.log2 then
      mkAppM ``singleMask #[x, mkNatLit m.log2]
    else if m != 0 && (m >>> lowBit) + 1 == 2^w then
      let p := mkNatLit (2^lowBit)
      let q := mkNatLit (2^w)
      let hp ← mkEqRefl p
      let hq ← mkEqRefl q
      let hm ← mkEqRefl mask
      pure <| mkApp9 (mkConst ``andFieldMaskLit) x p q mask (mkNatLit lowBit) (mkNatLit w) hp hq hm
    else return .continue
  let some (_, _, rhs') := (← inferType pf).eq? | return .continue
  let pf ← if swapped then
      mkEqTrans (← mkAppM ``Nat.and_comm #[mask, x]) pf
    else pure pf
  return .visit { expr := rhs', proof? := some pf }

/-- Two literal moduli collapse to one when either divides or bounds the other.
This keeps truncations in one canonical form under symbolic shifts, where the
goal is no longer linear. -/
simproc_decl natModMod (((_ : Nat) % _) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ inner bE := e | return .continue
  let_expr HMod.hMod _ _ _ _ x aE := inner | return .continue
  if aE.hasFVar || aE.hasMVar || bE.hasFVar || bE.hasMVar then return .continue
  let some a ← getNatValue? (← whnfR aE) | return .continue
  let some b ← getNatValue? (← whnfR bE) | return .continue
  if b != 0 && a % b == 0 then
    let pf := mkApp4 (mkConst ``modModDvd) x aE bE (← mkEqRefl (mkNatLit 0))
    return .visit { expr := ← mkAppM ``HMod.hMod #[x, bE], proof? := some pf }
  if a != 0 && a ≤ b then
    let t ← mkEqRefl (mkConst ``Bool.true)
    return .visit { expr := inner, proof? := some (mkApp5 (mkConst ``modModLe) x aE bE t t) }
  return .continue

/-- Syntactic lower bound on the number of trailing zero bits. It only chooses
the candidate modulus. The rewrite itself rests on the side conditions. -/
partial def trailingZeros (e : Expr) : MetaM Nat := do
  let e ← instantiateMVars e
  if !e.hasFVar && !e.hasMVar then
    if let some n ← getNatValue? (← whnfR e) then
      return if n == 0 then 4096 else (Nat.gcd n (2 ^ n.log2)).log2
  let litOf (t : Expr) : MetaM (Option Nat) := do
    if t.hasFVar || t.hasMVar then return none
    getNatValue? (← whnfR t)
  match_expr e with
  | HMul.hMul _ _ _ _ a b => return (← trailingZeros a) + (← trailingZeros b)
  | HAdd.hAdd _ _ _ _ a b => return min (← trailingZeros a) (← trailingZeros b)
  | HOr.hOr _ _ _ _ a b => return min (← trailingZeros a) (← trailingZeros b)
  | HXor.hXor _ _ _ _ a b => return min (← trailingZeros a) (← trailingZeros b)
  | HAnd.hAnd _ _ _ _ a b => return max (← trailingZeros a) (← trailingZeros b)
  | HMod.hMod _ _ _ _ a b => return min (← trailingZeros a) (← trailingZeros b)
  | HShiftLeft.hShiftLeft _ _ _ _ a b =>
    return (← trailingZeros a) + ((← litOf b).getD 0)
  | HDiv.hDiv _ _ _ _ a b =>
    match ← litOf b with
    | some d => if d != 0 && d == 2 ^ d.log2 then return (← trailingZeros a) - d.log2 else return 0
    | none => return 0
  | HPow.hPow _ _ _ _ a b =>
    match ← litOf a, ← litOf b with
    | some 2, some n => return n
    | _, _ => return 0
  | _ => return 0

/-- Propositions in the local context that share a variable with `seed`, directly
or through one another. -/
def relatedHyps (seed : Expr) : MetaM (List Expr) := do
  let fvarsOf (e : Expr) : MetaM (List FVarId) :=
    return (collectFVars {} (← instantiateMVars e)).fvarIds.toList
  let mut vars : FVarIdSet := {}
  for x in ← fvarsOf seed do vars := vars.insert x
  let mut pending := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then pending := pending.push (d.toExpr, ← fvarsOf d.type)
  let mut chosen := #[]
  let mut changed := true
  while changed do
    changed := false
    let mut rest := #[]
    for (h, fv) in pending do
      if fv.any vars.contains then
        chosen := chosen.push h
        for x in fv do vars := vars.insert x
        changed := true
      else rest := rest.push (h, fv)
    pending := rest
  return chosen.toList

/-- `omega` on the hypotheses connected to the goal, then on all of them. A large
fact about other variables cannot help unless it is contradictory by itself,
and it can exhaust the recursion limit of the linear solver. -/
def omegaGoal (g : MVarId) : MetaM Unit := do
  let seed ← g.getType
  let run (related : Bool) : MetaM Unit := do
    let some g' ← g.falseOrByContra | return ()
    g'.withContext do
      let hyps ← if related then relatedHyps seed else pure (← getLocalHyps).toList
      Lean.Elab.Tactic.Omega.omega hyps g' {}
  let s ← saveState
  try run true catch _ => s.restore; run false

/-- Prove a linear side condition from the local hypotheses, or give up. -/
def omega? (p : Expr) : MetaM (Option Expr) :=
  observing? do
    let g ← mkFreshExprSyntheticOpaqueMVar p
    omegaGoal g.mvarId!
    instantiateMVars g

/-- Find `k` with `2^k ∣ hi` and `lo < 2^k`, trying each operand as the high one.
Returns the two proofs applied to `hiLemma` or `loLemma`. -/
def disjointProof? (x y : Expr) (hiLemma loLemma : Name) : MetaM (Option Expr) := do
  let zero := mkNatLit 0
  for (hi, lo, lemmaName) in [(x, y, hiLemma), (y, x, loLemma)] do
    let k ← trailingZeros hi
    if k == 0 || k ≥ 4096 then continue
    let m := mkNatLit (2^k)
    let some hdiv ← omega? (← mkEq (← mkAppM ``HMod.hMod #[hi, m]) zero) | continue
    let some hlt ← omega? (← mkAppM ``LT.lt #[lo, m]) | continue
    let hm ← mkEqRefl m
    return some <| mkAppN (mkConst lemmaName) #[x, y, m, mkNatLit k, hm, hdiv, hlt]
  return none

simproc_decl natOrDisjoint ((_ : Nat) ||| (_ : Nat)) := fun e => do
  let_expr HOr.hOr _ _ _ _ x y := e | return .continue
  let some pf ← disjointProof? x y ``orDisjoint ``orDisjoint' | return .continue
  return .visit { expr := ← mkAppM ``HAdd.hAdd #[x, y], proof? := some pf }

simproc_decl natXorDisjoint ((_ : Nat) ^^^ (_ : Nat)) := fun e => do
  let_expr HXor.hXor _ _ _ _ x y := e | return .continue
  let some pf ← disjointProof? x y ``xorDisjoint ``xorDisjoint' | return .continue
  return .visit { expr := ← mkAppM ``HAdd.hAdd #[x, y], proof? := some pf }

simproc_decl natAndDisjoint ((_ : Nat) &&& (_ : Nat)) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ x y := e | return .continue
  let some pf ← disjointProof? x y ``andDisjoint ``andDisjoint' | return .continue
  return .visit { expr := mkNatLit 0, proof? := some pf }

/-! ## Tactics -/

/-- Keep unsigned variables as BitVec.toNat atoms so that omega installs isLt
for every width, including expressions such as a register-file read. -/
syntax "trjitt_bv_words" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| trjitt_bv_words $[$loc]?) => `(tactic|
    simp -implicitDefEqProofs (config := { failIfUnchanged := false }) only [
      trjitt_bv_unfold, ge_iff_le, gt_iff_lt,
      ← UInt8.toNat_toBitVec, ← UInt16.toNat_toBitVec, ← UInt32.toNat_toBitVec,
      ← UInt64.toNat_toBitVec, ← Int32.toInt_toBitVec, ← Int64.toInt_toBitVec,
      $(mkIdent `int_toBitVec_meta):ident, UInt8.toBitVec_ofNat, UInt16.toBitVec_ofNat,
      UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, UInt8.toBitVec_ofNat', UInt16.toBitVec_ofNat',
      UInt32.toBitVec_ofNat', UInt64.toBitVec_ofNat', Int32.toBitVec_ofNat,
      Int64.toBitVec_ofNat, Int32.toBitVec_ofNat', Int64.toBitVec_ofNat',
      BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_ne,
      BitVec.ofNat_eq_ofNat, BitVec.zeroExtend_eq_setWidth] $[$loc]?)

syntax "trjitt_bv_normalize" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| trjitt_bv_normalize $[$loc]?) => `(tactic|
    simp -implicitDefEqProofs (config := { failIfUnchanged := false }) only [
      BitVec.ult, BitVec.ule, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq', BitVec.sshiftRight_eq', BitVec.reduceSMod,
      BitVec.toInt_sshiftRight, BitVec.slt_eq_decide,
      BitVec.sle_eq_decide, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond,
      BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_ne,
      BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_neg,
      BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor,
      BitVec.toNat_not, BitVec.toNat_ofNat,
      BitVec.toNat_ofBool, BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_sshiftRight_eq_toNat_emod, BitVec.toNat_signExtend,
      BitVec.toNat_setWidth, join64, BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat,
      BitVec.extractLsb_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Int.shiftRight_eq_div_pow, natMask, natAndDisjoint, natOrDisjoint, natXorDisjoint,
      Nat.zero_or, Nat.or_zero, Nat.zero_xor, Nat.xor_zero, Nat.zero_and, Nat.and_zero,
      Nat.mod_mod, natModMod, Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.reduceDiv,
      Nat.reduceSub, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, Bool.toNat_false,
      Bool.toNat_true, boolNat, Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_true,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq,
      bne_iff_ne, beq_eq_false_iff_ne, Bool.false_eq_true,
      true_iff, iff_true, false_iff, iff_false, true_and, and_true, false_or, or_false,
      ↓reduceIte] $[$loc]?)

/-- Normalize words to natural-number arithmetic and stop. Bit fields whose
supports are provably disjoint become sums, literal masks become quotients and
remainders. It never fails for lack of progress and never tries to close the
goal by arithmetic, so the caller sees and continues from the normal form. -/
syntax "trjitt_bv_norm" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| trjitt_bv_norm $[$loc]?) => `(tactic|
    (trjitt_bv_words $[$loc]? <;> trjitt_bv_normalize $[$loc]?))

/-- `omega`, preferring the hypotheses that mention the variables of the goal. -/
elab "trjitt_bv_omega" : tactic => liftMetaFinishingTactic omegaGoal

macro "trjitt_bv_finish" : tactic => `(tactic|
  trjitt_bv_normalize at *
  <;> first
    | trjitt_bv_omega
    | (repeat' (split at * <;> trjitt_bv_normalize at *)) <;> trjitt_bv_omega)

/-- One goal, already in word form: the linear remainder encoding first, then
the two wrap cases of each sum or difference when the modulus is symbolic.
On failure the goal is left normalized. -/
private def closeOrNormalize (g : MVarId) : TacticM (List MVarId) := do
  let attempt (tac : TSyntax `tactic) : TacticM Bool := do
    let s ← saveState
    setGoals [g]
    try
      evalTactic tac
      if (← getUnsolvedGoals).isEmpty then return true
      s.restore; return false
    catch _ => s.restore; return false
  if ← attempt (← `(tactic| trjitt_bv_finish)) then return []
  if ← attempt (← `(tactic| (simp only [wrapAdd, wrapSub] at * <;> trjitt_bv_finish))) then
    return []
  setGoals [g]
  evalTactic (← `(tactic| trjitt_bv_normalize at *))
  getUnsolvedGoals

/-- Returns the number of goals after splitting conjunctions, and those left. -/
private def arithCore : TacticM (Nat × List MVarId) := do
  evalTactic (← `(tactic| (try apply Bool.eq_iff_iff.mpr) <;> trjitt_bv_words at * <;>
    (repeat' apply And.intro)))
  let goals ← getUnsolvedGoals
  let mut residual := []
  for g in goals do
    unless ← g.isAssigned do
      residual := residual ++ (← closeOrNormalize g)
  return (goals.length, residual)

/-- Close every goal by word normalization and `omega`. Conjuncts are tried
one by one. If some remain, the error shows them in normal form. -/
elab "trjitt_bv_arith" : tactic => do
  let (_, residual) ← arithCore
  unless residual.isEmpty do
    throwError "trjitt_bv_arith: {residual.length} goal(s) remain after normalization. \
      Continue from `trjitt_bv_norm at *`, or use `trjitt_bv_progress`.\n{goalsToMessageData residual}"
  setGoals []

/-- Like `trjitt_bv_arith`, but the goals that arithmetic cannot close are
handed back in normal form. Fails only if no goal was closed. -/
elab "trjitt_bv_progress" : tactic => do
  let (total, residual) ← arithCore
  if total ≤ residual.length then
    throwError "trjitt_bv_progress: no goal closed\n{goalsToMessageData residual}"
  setGoals residual

#trjitt_verify_axioms boolNat
#trjitt_verify_axioms join64
#trjitt_verify_axioms wrapAdd
#trjitt_verify_axioms wrapSub
#trjitt_verify_axioms singleMask
#trjitt_verify_axioms or_eq_add_of_and_eq_zero
#trjitt_verify_axioms xor_eq_add_of_and_eq_zero
#trjitt_verify_axioms andDisjoint
#trjitt_verify_axioms orDisjoint
#trjitt_verify_axioms orDisjoint'
#trjitt_verify_axioms xorDisjoint
#trjitt_verify_axioms xorDisjoint'
#trjitt_verify_axioms andDisjoint'
#trjitt_verify_axioms andFieldMask
#trjitt_verify_axioms andFieldMaskLit
#trjitt_verify_axioms modModDvd
#trjitt_verify_axioms modModLe
#trjitt_verify_axioms pack
#trjitt_verify_axioms pack'
#trjitt_verify_axioms pack3
#trjitt_verify_axioms packHi
#trjitt_verify_axioms packLo
#trjitt_verify_axioms field
#trjitt_verify_axioms bvOr_eq_add
#trjitt_verify_axioms bvPack_toNat
#trjitt_verify_axioms bvPackHi
#trjitt_verify_axioms bvPackLo
#trjitt_verify_axioms bvField_toNat

end Trjitt.Tactics.BvArith
