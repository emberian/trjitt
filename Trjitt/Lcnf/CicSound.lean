/-
  Trjitt.Lcnf.CicSound
  Higher-Order Ground/State Functional DSL with Universe-Stratified `Sort 0` (`Prop`) Erasure
  & CPS/Krivine ANF Lowering to `Trjitt.Lcnf` — Universal Soundness & QTT Preservation.

  Note on scope: `CicExpr` is a fuel-bounded, higher-order, simply-typed ground/state
  functional DSL (NOT full dependent Calculus of Inductive Constructions and NOT connected
  directly to Lean's kernel `Lean.Expr` — see `Trjitt.Lcnf.ReflectDef` for Lean `Expr`
  reflection). Higher-order `lam`/`app` redexes are specialized at compile time via
  CPS/Krivine β-reduction into first-order QTT-linear `Trjitt.Lcnf` (`LcnfCode` / `LcnfFun`).

  1. Surface DSL (`CicDataTy`, `CicSort`, `CicTy`, `CicExpr`):
     - Universe-stratified sorts distinguishing `CicSort.prop` (`Sort 0`, `Prop` proof
       witnesses erased at compile time) from `CicSort.data` (`Sort 1`: `UInt64`, `Bool`,
       linear `GuestMem`, unboxed `UInt64 × UInt64`, tagged `UInt64 ⊕ UInt64`, and monadic
       `UInt64 × GuestMem` state results).
     - Curried `lam` / `app` β-redexes, `letE`, `letState`, `proofWitness`, 64-bit/32-bit
       ALU & comparison ops, `ite`, tagged sum `casesSum`, linear `memLoad` / `memStore`,
       `assertGuard`, and `abortWith`.
  2. Declarative dual-context (intuitionistic + linear token) typing `CicHasType` and
     fuel-indexed big-step evaluator `evalCic` backed by concrete `O(log D)` finite-map
     environments (`Std.TreeMap` / balanced binary trie, zero heap closure chains), where
     `Sort 0` proof witnesses genuinely exist at runtime in closures and environments.
  3. Pure, total (`0 MetaM`, `0 partial`, structurally recursive on `CicExpr`) CPS/Krivine
     ANF + QTT Quantity-Assignment & `Prop`-Erasure compiler (`lowerCicToLcnf`, `lowerCicFun`):
     - Assigns `LcnfQty.zero` and `.erasedProof` / `.erased` to every `Sort 0` (`Prop`)
       binder and proof argument (erasing proof subterms in 0 computational instructions).
     - Assigns `LcnfQty.one` to the linear `GuestMem` state token, universally satisfying
       `Trjitt.Lcnf.checkLinearToken` and `Trjitt.Lcnf.checkQttLinearFun`.
     - Properly unpacks compound pure top-level parameters (`pairU64`, `sumU64`) into fresh
       `.many` scalar parameters and cleanly rejects unsupported monadic `.stateU64`
       top-level parameters with a typed `CicFunParamError` (never silently dropping params).
     - Flattens nested expressions into A-Normal Form (`letVal`) and emits `jpDecl` join
       points for `ite` and `casesSum` with zero continuation duplication.
  4. `#trjitt_verify_axioms`-gated theorems:
     - `lowerCicToLcnf_checkLinearToken` & `lowerCicFun_checkQttLinear`: universal QTT &
       single-threaded linear state-token preservation for ALL well-typed `CicExpr` programs
       and top-level lowered `LcnfFun` functions.
     - `lowerCicToLcnf_sound` & `lowerCicToLcnf_erased_and_imp_sound`: universal semantic
       preservation proving `evalLcnf`, `.zero`-erased `eraseZeroQtyCode`, and imperative
       `evalLcnfImp` all produce the exact same `(UInt64, GuestMem)` outcome (including
       clean `.ok`, `.abort`, and hardware `.trap`s) as `evalCic`.
     - `fordism_data_erasure_unsound`: concrete falsifiability witness proving that
       mistakenly marking a `Sort 1` (`CicSort.data`) binder as `LcnfQty.zero` / erased
       breaks soundness on a well-typed program — certifying the `Sort 0` vs `Sort 1`
       boundary is tight.
     - Concrete non-vacuous witnesses: `cicVaultDeposit_nonVacuous_witness`,
       `cicCompoundParams_nonVacuous_witness`, and `cicUnsupportedStateParam_rejected`.
-/

import Trjitt.Lcnf.LinearCheck
import Trjitt.AxiomGate

namespace Trjitt.Lcnf.CicSound

open Trjitt.Sbpf
open Trjitt.Lcnf

/-! ### 1. Universe-Stratified CIC Types & Surface Expressions -/

/-- Computational data types residing in `Sort 1` (`Type 0`). -/
inductive CicDataTy where
  | u64      -- 64-bit unsigned scalar (`UInt64`, QTT `.many`)
  | bool     -- Boolean (`Bool`, QTT `.many`, `1`/`0` in LCNF)
  | mem      -- Linear Solana VM guest memory (`GuestMem`, QTT `.one`)
  | pairU64  -- Unboxed pair (`UInt64 × UInt64`, two `.many` scalars)
  | sumU64   -- Unboxed tagged sum (`UInt64 ⊕ UInt64`, tag ∈ {0,1} + payload)
  | stateU64 -- Monadic linear state result (`UInt64 × GuestMem`, `.many` + `.one`)
  deriving Repr, DecidableEq, Inhabited

/-- Pure (non-linear) `Sort 1` data types that do not carry a `.one` `GuestMem` token. -/
def CicDataTy.isPure : CicDataTy → Bool
  | .u64 | .bool | .pairU64 | .sumU64 => true
  | .mem | .stateU64                  => false

/-- Universe-stratified CIC sorts distinguishing `Sort 0` (`Prop`, computationally
    irrelevant) from `Sort 1` (`Type 0`, computationally relevant). -/
inductive CicSort where
  | prop                  -- `Sort 0` (`Prop`): proof witnesses & preconditions (QTT `.zero`)
  | data (ty : CicDataTy) -- `Sort 1` (`Type 0`): computational data & linear state
  deriving Repr, DecidableEq, Inhabited

/-- Canonical QTT usage grade determined by universe stratification:
    - `Sort 0` (`CicSort.prop`)      ↦ `LcnfQty.zero` (completely erased)
    - `Sort 1` (`CicSort.data .mem`) ↦ `LcnfQty.one`  (single-threaded linear state)
    - `Sort 1` (pure data)           ↦ `LcnfQty.many` (unrestricted computational data) -/
def CicSort.toLcnfQty : CicSort → LcnfQty
  | .prop      => .zero
  | .data .mem => .one
  | .data _    => .many

/-- Whether a `CicSort` is pure (either `Sort 0` `Prop` or non-linear `Sort 1` data). -/
def CicSort.isPure : CicSort → Bool
  | .prop     => true
  | .data dty => dty.isPure

/-- Full CIC types including curried dependent/monadic function types (`pi`). -/
inductive CicTy where
  | base (s : CicSort)
  | pi   (dom : CicSort) (cod : CicTy)
  deriving Repr, DecidableEq, Inhabited

/-- Return base sort after saturating all `pi` parameters. -/
def CicTy.resultSort : CicTy → CicSort
  | .base s   => s
  | .pi _ cod => cod.resultSort

/-- Whether a `CicTy` has no linear `GuestMem` parameter in its `pi` spine. -/
def CicTy.noMemArg : CicTy → Bool
  | .base _     => true
  | .pi dom cod => dom.isPure && cod.noMemArg

/-- 64-bit comparison operators mapping 1:1 to `Sbpf.JmpCond` and `LcnfPrimOp`. -/
inductive CicCmpOp where
  | eq
  | ne
  | lt   -- unsigned `<`
  | le   -- unsigned `≤`
  | gt   -- unsigned `>`
  | ge   -- unsigned `≥`
  | slt  -- signed `<`
  | sle  -- signed `≤`
  | sgt  -- signed `>`
  | sge  -- signed `≥`
  deriving Repr, DecidableEq, Inhabited

def CicCmpOp.toJmpCond : CicCmpOp → JmpCond
  | .eq  => .eq
  | .ne  => .ne
  | .lt  => .lt
  | .le  => .le
  | .gt  => .gt
  | .ge  => .ge
  | .slt => .slt
  | .sle => .sle
  | .sgt => .sgt
  | .sge => .sge

def CicCmpOp.toPrimOp : CicCmpOp → LcnfPrimOp
  | .eq  => .cmpEq
  | .ne  => .cmpNe
  | .lt  => .cmpUlt
  | .le  => .cmpUle
  | .gt  => .cmpUgt
  | .ge  => .cmpUge
  | .slt => .cmpLt
  | .sle => .cmpLe
  | .sgt => .cmpGt
  | .sge => .cmpGe

/-- Whether an `LcnfPrimOp` is total (never traps on division by zero or signed overflow). -/
def primOpIsTotal : LcnfPrimOp → Bool
  | .udiv64Checked | .umod64Checked | .sdiv64Checked | .smod64Checked
  | .udiv32Checked | .umod32Checked => false
  | _ => true

theorem evalPrimOp_total_isSome {op : LcnfPrimOp} (ht : primOpIsTotal op = true) (a b : UInt64) :
    ∃ r, evalPrimOp op a b = some r := by
  cases op <;> simp [primOpIsTotal] at ht <;>
    simp [evalPrimOp, evalAlu32, Version.enablePqr, Version.explicitSignExt]

theorem evalPrimOp_cmpOp (c : CicCmpOp) (a b : UInt64) :
    evalPrimOp c.toPrimOp a b = some (if evalJcc64 c.toJmpCond a b then 1 else 0) := by
  cases c <;> rfl

/-- Core universe-stratified dependent/monadic CIC expression AST (`CicExpr`). -/
inductive CicExpr where
  | var          (id : Nat)
  | litU64       (v : UInt64)
  | litBool      (b : Bool)
  | proofWitness (tag : Nat) (deps : List Nat)
  | primOp       (op : LcnfPrimOp) (lhs rhs : CicExpr)
  | cmpOp        (cmp : CicCmpOp) (lhs rhs : CicExpr)
  | mkPair       (fst snd : CicExpr)
  | fst          (p : CicExpr)
  | snd          (p : CicExpr)
  | inl          (v : CicExpr)
  | inr          (v : CicExpr)
  | memLoad      (w : MemWidth) (addr : CicExpr) (off : Int16) (tok : CicExpr)
  | memStore     (w : MemWidth) (addr : CicExpr) (off : Int16) (val : CicExpr) (tok : CicExpr)
  | mkState      (val : CicExpr) (tok : CicExpr)
  | abortWith    (errCode : UInt64) (tok : CicExpr)
  | assertGuard  (cmp : CicCmpOp) (lhs rhs : CicExpr) (errCode : UInt64)
                 (tok : CicExpr) (tokOutId : Nat) (body : CicExpr)
  | lam          (x : Nat) (dom : CicSort) (body : CicExpr)
  | app          (dom : CicSort) (fn arg : CicExpr)
  | letE         (x : Nat) (dom : CicSort) (rhs body : CicExpr)
  | letState     (xVal xTok : Nat) (rhs body : CicExpr)
  | ite          (resSort : CicSort) (cond thenBranch elseBranch : CicExpr)
  | casesSum     (resSort : CicSort) (scrut : CicExpr)
                 (xL : Nat) (leftBranch : CicExpr)
                 (xR : Nat) (rightBranch : CicExpr)
  deriving Repr, DecidableEq, Inhabited

/-! ### 2. Declarative Dual-Context Typing (`CicHasType`) -/

/-- Intuitionistic finite-map typing context (`O(log D)` balanced `Std.TreeMap`, zero heap
    closure chains) for `Sort 0` (`Prop`) and pure `Sort 1` (`u64`, `bool`, `pairU64`, `sumU64`)
    variables. Linear `GuestMem` tokens live separately in `liveTok` so they can never be
    duplicated or reused after consumption. -/
structure CicCtx where
  map : Std.TreeMap Nat CicSort compare

instance : Inhabited CicCtx := ⟨⟨∅⟩⟩

def CicCtx.empty : CicCtx := ⟨∅⟩

@[inline] def CicCtx.get (Γ : CicCtx) (k : Nat) : Option CicSort :=
  Γ.map[k]?

instance : CoeFun CicCtx (fun _ => Nat → Option CicSort) := ⟨CicCtx.get⟩

@[inline] def CicCtx.set (Γ : CicCtx) (x : Nat) (s : CicSort) : CicCtx :=
  ⟨Γ.map.insert x s⟩

@[simp] theorem CicCtx.empty_apply (k : Nat) : CicCtx.empty k = none :=
  Std.TreeMap.getElem?_emptyc

@[simp] theorem CicCtx.set_apply (Γ : CicCtx) (x k : Nat) (s : CicSort) :
    (Γ.set x s) k = if k == x then some s else Γ k := by
  change (Γ.map.insert x s)[k]? = if k == x then some s else Γ.map[k]?
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = x
  · subst h
    have hc : compare k k = Ordering.eq := (nat_compare_eq_iff k k).mpr rfl
    simp only [hc, ↓reduceIte, beq_self_eq_true]
  · have hc : compare x k ≠ Ordering.eq := fun heq => h ((nat_compare_eq_iff x k).mp heq).symm
    simp only [hc, ↓reduceIte, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true]

@[simp] theorem CicCtx.set_self (Γ : CicCtx) (x : Nat) (s : CicSort) :
    (Γ.set x s) x = some s := by
  simp [CicCtx.set_apply]

@[simp] theorem CicCtx.set_ne (Γ : CicCtx) (x k : Nat) (s : CicSort) (h : k ≠ x) :
    (Γ.set x s) k = Γ k := by
  simp [CicCtx.set_apply, beq_eq_false_iff_ne.mpr h]

/-- Declarative dual-context CIC typing judgment `CicHasType Γ liveTok allowTrap e ty`:
    - `Γ`: intuitionistic context (`Sort 0` `Prop` and pure `Sort 1` data)
    - `liveTok`: optional unique live linear `.one` `GuestMem` variable ID (disjoint from `Γ`)
    - `allowTrap`: `true` in computational `Sort 1` code; `false` inside `Sort 0` `Prop`
      terms (ensuring `Prop` proof terms are pure and never trap or mutate memory). -/
inductive CicHasType : CicCtx → Option Nat → Bool → CicExpr → CicTy → Prop where
  | varPure {Γ liveTok allowTrap x s} :
      Γ x = some s →
      s.isPure = true →
      CicHasType Γ liveTok allowTrap (.var x) (.base s)
  | varMem {Γ allowTrap tok} :
      CicHasType Γ (some tok) allowTrap (.var tok) (.base (.data .mem))
  | litU64 {Γ liveTok allowTrap v} :
      CicHasType Γ liveTok allowTrap (.litU64 v) (.base (.data .u64))
  | litBool {Γ liveTok allowTrap b} :
      CicHasType Γ liveTok allowTrap (.litBool b) (.base (.data .bool))
  | proofWitness {Γ liveTok allowTrap tag deps} :
      (∀ d ∈ deps, ∃ s, Γ d = some s ∧ s.isPure = true) →
      CicHasType Γ liveTok allowTrap (.proofWitness tag deps) (.base .prop)
  | primOp {Γ liveTok allowTrap op l r} :
      (allowTrap = true ∨ primOpIsTotal op = true) →
      CicHasType Γ none allowTrap l (.base (.data .u64)) →
      CicHasType Γ none allowTrap r (.base (.data .u64)) →
      CicHasType Γ liveTok allowTrap (.primOp op l r) (.base (.data .u64))
  | cmpOp {Γ liveTok allowTrap cmp l r} :
      CicHasType Γ none allowTrap l (.base (.data .u64)) →
      CicHasType Γ none allowTrap r (.base (.data .u64)) →
      CicHasType Γ liveTok allowTrap (.cmpOp cmp l r) (.base (.data .bool))
  | mkPair {Γ liveTok allowTrap a b} :
      CicHasType Γ none allowTrap a (.base (.data .u64)) →
      CicHasType Γ none allowTrap b (.base (.data .u64)) →
      CicHasType Γ liveTok allowTrap (.mkPair a b) (.base (.data .pairU64))
  | fst {Γ liveTok allowTrap p} :
      CicHasType Γ none allowTrap p (.base (.data .pairU64)) →
      CicHasType Γ liveTok allowTrap (.fst p) (.base (.data .u64))
  | snd {Γ liveTok allowTrap p} :
      CicHasType Γ none allowTrap p (.base (.data .pairU64)) →
      CicHasType Γ liveTok allowTrap (.snd p) (.base (.data .u64))
  | inl {Γ liveTok allowTrap v} :
      CicHasType Γ none allowTrap v (.base (.data .u64)) →
      CicHasType Γ liveTok allowTrap (.inl v) (.base (.data .sumU64))
  | inr {Γ liveTok allowTrap v} :
      CicHasType Γ none allowTrap v (.base (.data .u64)) →
      CicHasType Γ liveTok allowTrap (.inr v) (.base (.data .sumU64))
  | memLoad {Γ liveTok w addr off tokExpr} :
      CicHasType Γ none true addr (.base (.data .u64)) →
      CicHasType Γ liveTok true tokExpr (.base (.data .mem)) →
      CicHasType Γ liveTok true (.memLoad w addr off tokExpr) (.base (.data .stateU64))
  | memStore {Γ liveTok w addr off val tokExpr} :
      CicHasType Γ none true addr (.base (.data .u64)) →
      CicHasType Γ none true val (.base (.data .u64)) →
      CicHasType Γ liveTok true tokExpr (.base (.data .mem)) →
      CicHasType Γ liveTok true (.memStore w addr off val tokExpr) (.base (.data .mem))
  | mkState {Γ liveTok val tokExpr} :
      CicHasType Γ none true val (.base (.data .u64)) →
      CicHasType Γ liveTok true tokExpr (.base (.data .mem)) →
      CicHasType Γ liveTok true (.mkState val tokExpr) (.base (.data .stateU64))
  | abortWith {Γ liveTok errCode tokExpr} :
      CicHasType Γ liveTok true tokExpr (.base (.data .mem)) →
      CicHasType Γ liveTok true (.abortWith errCode tokExpr) (.base (.data .stateU64))
  | assertGuard {Γ liveTok cmp lhs rhs errCode tokExpr tokOutId body ty} :
      Γ tokOutId = none →
      CicHasType Γ none true lhs (.base (.data .u64)) →
      CicHasType Γ none true rhs (.base (.data .u64)) →
      CicHasType Γ liveTok true tokExpr (.base (.data .mem)) →
      CicHasType Γ (some tokOutId) true body ty →
      CicHasType Γ liveTok true (.assertGuard cmp lhs rhs errCode tokExpr tokOutId body) ty
  | lamPure {Γ liveTok allowTrap x dom body cod} :
      dom.isPure = true →
      liveTok ≠ some x →
      CicHasType (Γ.set x dom) liveTok allowTrap body cod →
      CicHasType Γ liveTok allowTrap (.lam x dom body) (.pi dom cod)
  | lamMem {Γ x body cod} :
      Γ x = none →
      CicHasType Γ (some x) true body cod →
      CicHasType Γ none true (.lam x (.data .mem) body) (.pi (.data .mem) cod)
  | appProp {Γ liveTok allowTrap fn arg cod} :
      CicHasType Γ none false arg (.base .prop) →
      CicHasType Γ liveTok allowTrap fn (.pi .prop cod) →
      CicHasType Γ liveTok allowTrap (.app .prop fn arg) cod
  | appPureData {Γ liveTok allowTrap dty fn arg cod} :
      dty.isPure = true →
      CicHasType Γ none allowTrap arg (.base (.data dty)) →
      CicHasType Γ liveTok allowTrap fn (.pi (.data dty) cod) →
      CicHasType Γ liveTok allowTrap (.app (.data dty) fn arg) cod
  | appMem {Γ liveTok fn arg cod} :
      CicHasType Γ liveTok true arg (.base (.data .mem)) →
      CicHasType Γ none true fn (.pi (.data .mem) cod) →
      CicHasType Γ liveTok true (.app (.data .mem) fn arg) cod
  | letProp {Γ liveTok allowTrap x rhs body ty} :
      liveTok ≠ some x →
      CicHasType Γ none false rhs (.base .prop) →
      CicHasType (Γ.set x .prop) liveTok allowTrap body ty →
      CicHasType Γ liveTok allowTrap (.letE x .prop rhs body) ty
  | letPureData {Γ liveTok allowTrap x dty rhs body ty} :
      dty.isPure = true →
      liveTok ≠ some x →
      CicHasType Γ none allowTrap rhs (.base (.data dty)) →
      CicHasType (Γ.set x (.data dty)) liveTok allowTrap body ty →
      CicHasType Γ liveTok allowTrap (.letE x (.data dty) rhs body) ty
  | letMem {Γ liveTok x rhs body ty} :
      Γ x = none →
      CicHasType Γ liveTok true rhs (.base (.data .mem)) →
      CicHasType Γ (some x) true body ty →
      CicHasType Γ liveTok true (.letE x (.data .mem) rhs body) ty
  | letState {Γ liveTok xVal xTok rhs body ty} :
      xVal ≠ xTok →
      Γ xTok = none →
      CicHasType Γ liveTok true rhs (.base (.data .stateU64)) →
      CicHasType (Γ.set xVal (.data .u64)) (some xTok) true body ty →
      CicHasType Γ liveTok true (.letState xVal xTok rhs body) ty
  | ite {Γ liveTok allowTrap resSort cond t f ty} :
      ty.resultSort = resSort →
      CicHasType Γ none allowTrap cond (.base (.data .bool)) →
      CicHasType Γ liveTok allowTrap t ty →
      CicHasType Γ liveTok allowTrap f ty →
      CicHasType Γ liveTok allowTrap (.ite resSort cond t f) ty
  | casesSum {Γ liveTok allowTrap resSort scrut xL bodyL xR bodyR ty} :
      ty.resultSort = resSort →
      liveTok ≠ some xL →
      liveTok ≠ some xR →
      CicHasType Γ none allowTrap scrut (.base (.data .sumU64)) →
      CicHasType (Γ.set xL (.data .u64)) liveTok allowTrap bodyL ty →
      CicHasType (Γ.set xR (.data .u64)) liveTok allowTrap bodyR ty →
      CicHasType Γ liveTok allowTrap (.casesSum resSort scrut xL bodyL xR bodyR) ty

/-- Without a live linear token (`liveTok = none`) and without a `.mem` parameter,
    no well-typed CIC term can forge a linear `.mem` or `.stateU64` result. -/
theorem cicHasType_none_pure {Γ : CicCtx} {allowTrap : Bool} {e : CicExpr} {ty : CicTy}
    (hty : CicHasType Γ none allowTrap e ty) :
    ty.noMemArg = true → ty.resultSort.isPure = true := by
  generalize hl : (none : Option Nat) = liveTok at hty
  induction hty with
  | varPure _ hp => intro _; exact hp
  | varMem => cases hl
  | litU64 | litBool | proofWitness | primOp | cmpOp | mkPair | fst | snd | inl | inr =>
    intro _; rfl
  | memLoad _ _ _ iht | memStore _ _ _ _ _ iht | mkState _ _ _ iht | abortWith _ iht =>
    intro _; exact False.elim (by simpa [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] using iht hl rfl)
  | assertGuard _ _ _ _ _ _ _ iht _ =>
    intro _; exact False.elim (by simpa [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] using iht hl rfl)
  | lamPure hp _ _ ihb =>
    intro hnm
    simp only [CicTy.noMemArg, hp, Bool.true_and] at hnm
    exact ihb hl hnm
  | lamMem =>
    intro hnm
    simp [CicTy.noMemArg, CicSort.isPure, CicDataTy.isPure] at hnm
  | appProp _ _ _ ihf =>
    intro hnm
    exact ihf hl (by simpa [CicTy.noMemArg, CicSort.isPure] using hnm)
  | appPureData hp _ _ _ ihf =>
    intro hnm
    exact ihf hl (by simpa [CicTy.noMemArg, CicSort.isPure, hp] using hnm)
  | appMem _ _ iha _ =>
    intro _; exact False.elim (by simpa [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] using iha hl rfl)
  | letProp _ _ _ _ ihb | letPureData _ _ _ _ _ ihb =>
    intro hnm; exact ihb hl hnm
  | letMem _ _ _ ihr _ =>
    intro _; exact False.elim (by simpa [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] using ihr hl rfl)
  | letState _ _ _ _ ihr _ =>
    intro _; exact False.elim (by simpa [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] using ihr hl rfl)
  | ite _ _ _ _ _ iht _ =>
    intro hnm; exact iht hl hnm
  | casesSum _ _ _ _ _ _ _ ihl _ =>
    intro hnm; exact ihl hl hnm

/-- Count of non-pure (`mem`/`stateU64`) parameters in a `CicTy`'s `pi` spine. -/
def CicTy.nonPureArgCount : CicTy → Nat
  | .base _     => 0
  | .pi dom cod => (if dom.isPure then 0 else 1) + cod.nonPureArgCount

theorem noMemArg_of_nonPureArgCount_zero :
    ∀ {ty : CicTy}, ty.nonPureArgCount = 0 → ty.noMemArg = true
  | .base _, _ => rfl
  | .pi dom cod, h => by
    simp only [CicTy.nonPureArgCount] at h
    cases hp : dom.isPure with
    | false => simp [hp] at h
    | true =>
      simp only [hp, ↓reduceIte, Nat.zero_add] at h
      simp [CicTy.noMemArg, hp, noMemArg_of_nonPureArgCount_zero h]

/-- Linear resource discipline: a term with an already-live token (`liveTok = some _`) can
    NEVER take another linear parameter (`nonPureArgCount = 0`), and a term with `liveTok = none`
    can take AT MOST ONE (`nonPureArgCount ≤ 1`). -/
theorem cicHasType_nonPureArgCount {Γ : CicCtx} {liveTok : Option Nat} {allowTrap : Bool}
    {e : CicExpr} {ty : CicTy} (hty : CicHasType Γ liveTok allowTrap e ty) :
    ty.nonPureArgCount ≤ (if liveTok.isSome then 0 else 1) := by
  induction hty with
  | varPure | varMem | litU64 | litBool | proofWitness | primOp | cmpOp
  | mkPair | fst | snd | inl | inr | memLoad | memStore | mkState | abortWith =>
    simp [CicTy.nonPureArgCount]
  | assertGuard _ _ _ _ _ _ _ _ ihb =>
    simp only [Option.isSome_some, ↓reduceIte, Nat.le_zero] at ihb
    omega
  | lamPure hp _ _ ihb =>
    simp only [CicTy.nonPureArgCount, hp, ↓reduceIte, Nat.zero_add]
    exact ihb
  | lamMem _ _ ihb =>
    simp only [Option.isSome_some, ↓reduceIte, Nat.le_zero] at ihb
    simp [CicTy.nonPureArgCount, CicSort.isPure, CicDataTy.isPure, ihb]
  | appProp _ _ _ ihf =>
    simp only [CicTy.nonPureArgCount, CicSort.isPure, ↓reduceIte, Nat.zero_add] at ihf
    exact ihf
  | appPureData hp _ _ _ ihf =>
    simp only [CicTy.nonPureArgCount, CicSort.isPure, hp, ↓reduceIte, Nat.zero_add] at ihf
    exact ihf
  | appMem _ _ _ ihf =>
    simp only [CicTy.nonPureArgCount, CicSort.isPure, CicDataTy.isPure, Bool.false_eq_true,
      ↓reduceIte, Option.isSome_none] at ihf
    omega
  | letProp _ _ _ _ ihb | letPureData _ _ _ _ _ ihb =>
    exact ihb
  | letMem _ _ _ _ ihb | letState _ _ _ _ _ ihb =>
    simp only [Option.isSome_some, ↓reduceIte, Nat.le_zero] at ihb
    omega
  | ite _ _ _ _ _ iht _ =>
    exact iht
  | casesSum _ _ _ _ _ _ _ ihl _ =>
    exact ihl

theorem cicHasType_some_noMemArg {Γ : CicCtx} {tok : Nat} {allowTrap : Bool}
    {e : CicExpr} {ty : CicTy} (hty : CicHasType Γ (some tok) allowTrap e ty) :
    ty.noMemArg = true := by
  have h := cicHasType_nonPureArgCount hty
  simp only [Option.isSome_some, ↓reduceIte, Nat.le_zero] at h
  exact noMemArg_of_nonPureArgCount_zero h

theorem cicHasType_none_piMem_cod_noMemArg {Γ : CicCtx} {allowTrap : Bool}
    {e : CicExpr} {cod : CicTy} (hty : CicHasType Γ none allowTrap e (.pi (.data .mem) cod)) :
    cod.noMemArg = true := by
  have h := cicHasType_nonPureArgCount hty
  simp only [CicTy.nonPureArgCount, CicSort.isPure, CicDataTy.isPure, Bool.false_eq_true,
    ↓reduceIte, Option.isSome_none] at h
  exact noMemArg_of_nonPureArgCount_zero (by omega)

/-! ### 3. Big-Step Surface CIC Semantics (`evalCic`) with Live `Sort 0` Proof Values -/

/-- Runtime `Sort 0` proof witness value carried explicitly in `evalCic` (and completely
    erased by `lowerCicToLcnf`). -/
inductive CicProofVal where
  | witness (tag : Nat) (depVals : List UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- Concrete invariant-free bijective binary trie mapping `Nat` keys to values in `O(log K)`
    time with zero heap closure chains and zero well-formedness proof field (so it nests
    cleanly inside `CicVal.clos` under Lean's kernel positivity checker). -/
inductive NatTrie (V : Type) where
  | empty
  | node (val : Option V) (left right : NatTrie V)
  deriving Inhabited

def NatTrie.get {V : Type} : NatTrie V → Nat → Option V
  | .empty, _ => none
  | .node v l r, k =>
    if hk : k = 0 then v
    else if k % 2 == 1 then l.get ((k - 1) / 2)
    else r.get ((k - 1) / 2)
termination_by _ k => k
decreasing_by all_goals omega

def NatTrie.set {V : Type} (t : NatTrie V) (k : Nat) (x : V) : NatTrie V :=
  match t with
  | .empty =>
    if hk : k = 0 then .node (some x) .empty .empty
    else if k % 2 == 1 then .node none (NatTrie.empty.set ((k - 1) / 2) x) .empty
    else .node none .empty (NatTrie.empty.set ((k - 1) / 2) x)
  | .node v l r =>
    if hk : k = 0 then .node (some x) l r
    else if k % 2 == 1 then .node v (l.set ((k - 1) / 2) x) r
    else .node v l (r.set ((k - 1) / 2) x)
termination_by k
decreasing_by all_goals omega

instance {V : Type} : CoeFun (NatTrie V) (fun _ => Nat → Option V) := ⟨NatTrie.get⟩

@[simp] theorem NatTrie.get_empty {V : Type} (k : Nat) :
    (NatTrie.empty : NatTrie V).get k = none := by
  rw [NatTrie.get]

theorem NatTrie.get_set {V : Type} (x : V) :
    ∀ (k : Nat) (t : NatTrie V) (q : Nat),
      (t.set k x).get q = if q == k then some x else t.get q := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t q
    cases t with
    | empty =>
      rw [NatTrie.set]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte]
        simp only [NatTrie.get_empty]
        rw [NatTrie.get]
        by_cases hq0 : q = 0
        · subst hq0; simp
        · simp only [hq0, ↓reduceDIte, beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ↓reduceIte]
          split <;> simp [NatTrie.get_empty]
      · simp only [hk0, ↓reduceDIte]
        by_cases hkp : k % 2 = 1
        · have hkpb : (k % 2 == 1) = true := beq_iff_eq.mpr hkp
          simp only [hkpb, ↓reduceIte, NatTrie.get_empty]
          rw [NatTrie.get]
          by_cases hq0 : q = 0
          · subst hq0; simp [beq_eq_false_iff_ne.mpr (Ne.symm hk0)]
          · simp only [hq0, ↓reduceDIte]
            by_cases hqp : q % 2 = 1
            · have hqpb : (q % 2 == 1) = true := beq_iff_eq.mpr hqp
              simp only [hqpb, ↓reduceIte]
              rw [ih ((k - 1) / 2) (by omega) .empty ((q - 1) / 2), NatTrie.get_empty]
              have heq : ((q - 1) / 2 == (k - 1) / 2) = (q == k) := by
                rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
              rw [heq]
            · have hqpb : (q % 2 == 1) = false := beq_eq_false_iff_ne.mpr hqp
              have hne : q ≠ k := by omega
              simp [hqpb, beq_eq_false_iff_ne.mpr hne]
        · have hkpb : (k % 2 == 1) = false := beq_eq_false_iff_ne.mpr hkp
          simp only [hkpb, Bool.false_eq_true, ↓reduceIte, NatTrie.get_empty]
          rw [NatTrie.get]
          by_cases hq0 : q = 0
          · subst hq0; simp [beq_eq_false_iff_ne.mpr (Ne.symm hk0)]
          · simp only [hq0, ↓reduceDIte]
            by_cases hqp : q % 2 = 1
            · have hqpb : (q % 2 == 1) = true := beq_iff_eq.mpr hqp
              have hne : q ≠ k := by omega
              simp [hqpb, beq_eq_false_iff_ne.mpr hne]
            · have hqpb : (q % 2 == 1) = false := beq_eq_false_iff_ne.mpr hqp
              simp only [hqpb, Bool.false_eq_true, ↓reduceIte]
              rw [ih ((k - 1) / 2) (by omega) .empty ((q - 1) / 2), NatTrie.get_empty]
              have heq : ((q - 1) / 2 == (k - 1) / 2) = (q == k) := by
                rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
              rw [heq]
    | node v l r =>
      rw [NatTrie.set]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte]
        rw [NatTrie.get, NatTrie.get]
        by_cases hq0 : q = 0
        · subst hq0; simp
        · simp only [hq0, ↓reduceDIte, beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ↓reduceIte]
      · simp only [hk0, ↓reduceDIte]
        by_cases hkp : k % 2 = 1
        · have hkpb : (k % 2 == 1) = true := beq_iff_eq.mpr hkp
          simp only [hkpb, ↓reduceIte]
          rw [NatTrie.get, NatTrie.get]
          by_cases hq0 : q = 0
          · subst hq0; simp [beq_eq_false_iff_ne.mpr (Ne.symm hk0)]
          · simp only [hq0, ↓reduceDIte]
            by_cases hqp : q % 2 = 1
            · have hqpb : (q % 2 == 1) = true := beq_iff_eq.mpr hqp
              simp only [hqpb, ↓reduceIte]
              rw [ih ((k - 1) / 2) (by omega) l ((q - 1) / 2)]
              have heq : ((q - 1) / 2 == (k - 1) / 2) = (q == k) := by
                rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
              rw [heq]
            · have hqpb : (q % 2 == 1) = false := beq_eq_false_iff_ne.mpr hqp
              have hne : q ≠ k := by omega
              simp [hqpb, beq_eq_false_iff_ne.mpr hne]
        · have hkpb : (k % 2 == 1) = false := beq_eq_false_iff_ne.mpr hkp
          simp only [hkpb, Bool.false_eq_true, ↓reduceIte]
          rw [NatTrie.get, NatTrie.get]
          by_cases hq0 : q = 0
          · subst hq0; simp [beq_eq_false_iff_ne.mpr (Ne.symm hk0)]
          · simp only [hq0, ↓reduceDIte]
            by_cases hqp : q % 2 = 1
            · have hqpb : (q % 2 == 1) = true := beq_iff_eq.mpr hqp
              have hne : q ≠ k := by omega
              simp [hqpb, beq_eq_false_iff_ne.mpr hne]
            · have hqpb : (q % 2 == 1) = false := beq_eq_false_iff_ne.mpr hqp
              simp only [hqpb, Bool.false_eq_true, ↓reduceIte]
              rw [ih ((k - 1) / 2) (by omega) r ((q - 1) / 2)]
              have heq : ((q - 1) / 2 == (k - 1) / 2) = (q == k) := by
                rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
              rw [heq]

/-- Runtime DSL value in `evalCic`. -/
inductive CicVal where
  | proof (p : CicProofVal)
  | u64   (v : UInt64)
  | bool  (b : Bool)
  | mem   (m : GuestMem)
  | pair  (a b : UInt64)
  | sum   (isRight : Bool) (payload : UInt64)
  | state (v : UInt64) (m : GuestMem)
  | clos  (cenv : NatTrie CicVal) (x : Nat) (dom : CicSort) (body : CicExpr)
  deriving Inhabited

/-- Runtime finite-map DSL environment (`O(log K)` concrete binary trie, zero heap closure chains). -/
abbrev CicEnv := NatTrie CicVal

def CicEnv.empty : CicEnv := NatTrie.empty

@[inline] def CicEnv.set (env : CicEnv) (x : Nat) (v : CicVal) : CicEnv :=
  NatTrie.set env x v

@[simp] theorem CicEnv.empty_apply (k : Nat) : CicEnv.empty k = none :=
  NatTrie.get_empty k

@[simp] theorem CicEnv.set_apply (env : CicEnv) (x k : Nat) (v : CicVal) :
    (env.set x v) k = if k == x then some v else env k :=
  NatTrie.get_set v x env k

@[simp] theorem CicEnv.set_self (env : CicEnv) (x : Nat) (v : CicVal) :
    (env.set x v) x = some v := by
  simp [CicEnv.set_apply]

@[simp] theorem CicEnv.set_ne (env : CicEnv) (x k : Nat) (v : CicVal) (h : k ≠ x) :
    (env.set x v) k = env k := by
  simp [CicEnv.set_apply, beq_eq_false_iff_ne.mpr h]

/-- Evaluation outcome of `evalCic`. -/
inductive CicOutcome where
  | ok        (v : CicVal)
  | abort     (errCode : UInt64) (mem : GuestMem)
  | trap      (code : ExitCode)
  | outOfFuel
  | typeError
  deriving Inhabited

/-- Map a state-returning `CicOutcome` (`state v m` / `abort` / `trap`) to `LcnfOutcome`. -/
def cicOutcomeToLcnf : CicOutcome → LcnfOutcome
  | .ok (.state v m) => .ok v m
  | .abort err m     => .abort err m
  | .trap code       => .trap code
  | .outOfFuel       => .outOfFuel
  | _                => .typeError

/-- Fuel-indexed big-step evaluator for `CicExpr`.
    Notice that `Sort 0` proof witnesses (`proofWitness`), proof bindings (`letE x .prop`),
    and proof applications (`app .prop fn pf`) genuinely evaluate and populate `CicEnv`! -/
def evalCic : Nat → CicEnv → CicExpr → CicOutcome
  | 0, _, _ => .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .var id =>
      match env id with
      | some v => .ok v
      | none   => .typeError
    | .litU64 v => .ok (.u64 v)
    | .litBool b => .ok (.bool b)
    | .proofWitness tag deps =>
      let depVals := deps.filterMap fun id =>
        match env id with
        | some (.u64 v)  => some v
        | some (.bool b) => some (if b then 1 else 0)
        | _              => none
      .ok (.proof (.witness tag depVals))
    | .primOp op lhs rhs =>
      match evalCic fuel env lhs with
      | .ok (.u64 lv) =>
        match evalCic fuel env rhs with
        | .ok (.u64 rv) =>
          match evalPrimOp op lv rv with
          | some res => .ok (.u64 res)
          | none     => .trap .divByZeroOrOverflow
        | .ok _ => .typeError
        | other => other
      | .ok _ => .typeError
      | other => other
    | .cmpOp cmp lhs rhs =>
      match evalCic fuel env lhs with
      | .ok (.u64 lv) =>
        match evalCic fuel env rhs with
        | .ok (.u64 rv) => .ok (.bool (evalJcc64 cmp.toJmpCond lv rv))
        | .ok _ => .typeError
        | other => other
      | .ok _ => .typeError
      | other => other
    | .mkPair a b =>
      match evalCic fuel env a with
      | .ok (.u64 va) =>
        match evalCic fuel env b with
        | .ok (.u64 vb) => .ok (.pair va vb)
        | .ok _ => .typeError
        | other => other
      | .ok _ => .typeError
      | other => other
    | .fst p =>
      match evalCic fuel env p with
      | .ok (.pair va _) => .ok (.u64 va)
      | .ok _ => .typeError
      | other => other
    | .snd p =>
      match evalCic fuel env p with
      | .ok (.pair _ vb) => .ok (.u64 vb)
      | .ok _ => .typeError
      | other => other
    | .inl v =>
      match evalCic fuel env v with
      | .ok (.u64 u) => .ok (.sum false u)
      | .ok _ => .typeError
      | other => other
    | .inr v =>
      match evalCic fuel env v with
      | .ok (.u64 u) => .ok (.sum true u)
      | .ok _ => .typeError
      | other => other
    | .memLoad w addr off tokExpr =>
      match evalCic fuel env addr with
      | .ok (.u64 baseAddr) =>
        match evalCic fuel env tokExpr with
        | .ok (.mem m) =>
          match m.load w (effMemAddr baseAddr off) with
          | some v => .ok (.state v m)
          | none   => .trap .accessViolation
        | .ok _ => .typeError
        | other => other
      | .ok _ => .typeError
      | other => other
    | .memStore w addr off val tokExpr =>
      match evalCic fuel env addr with
      | .ok (.u64 baseAddr) =>
        match evalCic fuel env val with
        | .ok (.u64 v) =>
          match evalCic fuel env tokExpr with
          | .ok (.mem m) =>
            match m.store w (effMemAddr baseAddr off) v with
            | some m' => .ok (.mem m')
            | none    => .trap .accessViolation
          | .ok _ => .typeError
          | other => other
        | .ok _ => .typeError
        | other => other
      | .ok _ => .typeError
      | other => other
    | .mkState val tokExpr =>
      match evalCic fuel env val with
      | .ok (.u64 v) =>
        match evalCic fuel env tokExpr with
        | .ok (.mem m) => .ok (.state v m)
        | .ok _ => .typeError
        | other => other
      | .ok _ => .typeError
      | other => other
    | .abortWith errCode tokExpr =>
      match evalCic fuel env tokExpr with
      | .ok (.mem m) => .abort errCode m
      | .ok _ => .typeError
      | other => other
    | .assertGuard cmp lhs rhs errCode tokExpr tokOutId body =>
      match evalCic fuel env lhs with
      | .ok (.u64 lv) =>
        match evalCic fuel env rhs with
        | .ok (.u64 rv) =>
          match evalCic fuel env tokExpr with
          | .ok (.mem m) =>
            if evalJcc64 cmp.toJmpCond lv rv then
              evalCic fuel (env.set tokOutId (.mem m)) body
            else
              .abort errCode m
          | .ok _ => .typeError
          | other => other
        | .ok _ => .typeError
        | other => other
      | .ok _ => .typeError
      | other => other
    | .lam x dom body =>
      .ok (.clos env x dom body)
    | .app _dom fn arg =>
      match evalCic fuel env arg with
      | .ok vArg =>
        match evalCic fuel env fn with
        | .ok (.clos cenv x _ body) =>
          evalCic fuel (CicEnv.set cenv x vArg) body
        | .ok _ => .typeError
        | other => other
      | other => other
    | .letE x _dom rhs body =>
      match evalCic fuel env rhs with
      | .ok vRhs => evalCic fuel (env.set x vRhs) body
      | other    => other
    | .letState xVal xTok rhs body =>
      match evalCic fuel env rhs with
      | .ok (.state v m) => evalCic fuel ((env.set xVal (.u64 v)).set xTok (.mem m)) body
      | .ok _ => .typeError
      | other => other
    | .ite _ cond t f =>
      match evalCic fuel env cond with
      | .ok (.bool b) =>
        if b then evalCic fuel env t else evalCic fuel env f
      | .ok _ => .typeError
      | other => other
    | .casesSum _ scrut xL bodyL xR bodyR =>
      match evalCic fuel env scrut with
      | .ok (.sum false u) => evalCic fuel (env.set xL (.u64 u)) bodyL
      | .ok (.sum true  u) => evalCic fuel (env.set xR (.u64 u)) bodyR
      | .ok _ => .typeError
      | other => other

/-- Apply an evaluated CIC value to a stack of already-evaluated arguments. -/
def applyCicArgs : Nat → CicVal → List CicVal → CicOutcome
  | _, v, [] => .ok v
  | 0, _, _ :: _ => .outOfFuel
  | fuel + 1, .clos cenv x _ body, a :: rest =>
    match evalCic fuel (CicEnv.set cenv x a) body with
    | .ok v' => applyCicArgs fuel v' rest
    | other  => other
  | _ + 1, _, _ :: _ => .typeError

/-- Combined evaluation of `e` applied to already-evaluated argument stack `args`. -/
def evalCicWithArgs (fuel : Nat) (env : CicEnv) (e : CicExpr) (args : List CicVal) : CicOutcome :=
  match evalCic fuel env e with
  | .ok v => applyCicArgs fuel v args
  | other => other

/-- Fuel monotonicity of `evalCic`. -/
theorem evalCic_fuel_mono :
    ∀ {fuel fuel' : Nat} {env : CicEnv} {e : CicExpr} {res : CicOutcome},
      evalCic fuel env e = res →
      res ≠ .outOfFuel →
      fuel ≤ fuel' →
      evalCic fuel' env e = res := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ res h hne _
    simp [evalCic] at h
    exact absurd h.symm hne
  | succ f ih =>
    intro fuel' env e res h hne hle
    cases fuel' with
    | zero => omega
    | succ f' =>
      have hff' : f ≤ f' := by omega
      cases e with
      | var _ | litU64 _ | litBool _ | proofWitness _ _ | lam _ _ _ =>
        simpa [evalCic] using h
      | primOp op l r =>
        simp only [evalCic] at h ⊢
        cases hl : evalCic f env l with
        | outOfFuel => simp [hl] at h; exact absurd h.symm hne
        | ok v =>
          rw [ih hl (by intro h'; cases h') hff']
          cases v with
          | u64 lv =>
            simp only [hl] at h ⊢
            cases hr : evalCic f env r with
            | outOfFuel => simp [hr] at h; exact absurd h.symm hne
            | _ =>
              rw [ih hr (by intro h'; cases h') hff']
              simpa [hr] using h
          | _ => simpa [hl] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih hl (by intro h'; cases h') hff']
          simpa [hl] using h
      | cmpOp cmp l r =>
        simp only [evalCic] at h ⊢
        cases hl : evalCic f env l with
        | outOfFuel => simp [hl] at h; exact absurd h.symm hne
        | ok v =>
          rw [ih hl (by intro h'; cases h') hff']
          cases v with
          | u64 lv =>
            simp only [hl] at h ⊢
            cases hr : evalCic f env r with
            | outOfFuel => simp [hr] at h; exact absurd h.symm hne
            | _ =>
              rw [ih hr (by intro h'; cases h') hff']
              simpa [hr] using h
          | _ => simpa [hl] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih hl (by intro h'; cases h') hff']
          simpa [hl] using h
      | mkPair a b =>
        simp only [evalCic] at h ⊢
        cases ha : evalCic f env a with
        | outOfFuel => simp [ha] at h; exact absurd h.symm hne
        | ok va =>
          rw [ih ha (by intro h'; cases h') hff']
          cases va with
          | u64 u1 =>
            simp only [ha] at h ⊢
            cases hb : evalCic f env b with
            | outOfFuel => simp [hb] at h; exact absurd h.symm hne
            | _ =>
              rw [ih hb (by intro h'; cases h') hff']
              simpa [hb] using h
          | _ => simpa [ha] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih ha (by intro h'; cases h') hff']
          simpa [ha] using h
      | fst p | snd p | inl p | inr p | abortWith _ p =>
        simp only [evalCic] at h ⊢
        cases hp : evalCic f env p with
        | outOfFuel => simp [hp] at h; exact absurd h.symm hne
        | _ =>
          rw [ih hp (by intro h'; cases h') hff']
          simpa [hp] using h
      | memLoad w addr off tokExpr =>
        simp only [evalCic] at h ⊢
        cases ha : evalCic f env addr with
        | outOfFuel => simp [ha] at h; exact absurd h.symm hne
        | ok va =>
          rw [ih ha (by intro h'; cases h') hff']
          cases va with
          | u64 u =>
            simp only [ha] at h ⊢
            cases ht : evalCic f env tokExpr with
            | outOfFuel => simp [ht] at h; exact absurd h.symm hne
            | _ =>
              rw [ih ht (by intro h'; cases h') hff']
              simpa [ht] using h
          | _ => simpa [ha] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih ha (by intro h'; cases h') hff']
          simpa [ha] using h
      | memStore w addr off val tokExpr =>
        simp only [evalCic] at h ⊢
        cases ha : evalCic f env addr with
        | outOfFuel => simp [ha] at h; exact absurd h.symm hne
        | ok va =>
          rw [ih ha (by intro h'; cases h') hff']
          cases va with
          | u64 u =>
            simp only [ha] at h ⊢
            cases hv : evalCic f env val with
            | outOfFuel => simp [hv] at h; exact absurd h.symm hne
            | ok vv =>
              rw [ih hv (by intro h'; cases h') hff']
              cases vv with
              | u64 v =>
                simp only [hv] at h ⊢
                cases ht : evalCic f env tokExpr with
                | outOfFuel => simp [ht] at h; exact absurd h.symm hne
                | _ =>
                  rw [ih ht (by intro h'; cases h') hff']
                  simpa [ht] using h
              | _ => simpa [hv] using h
            | abort _ _ | trap _ | typeError =>
              rw [ih hv (by intro h'; cases h') hff']
              simpa [hv] using h
          | _ => simpa [ha] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih ha (by intro h'; cases h') hff']
          simpa [ha] using h
      | mkState val tokExpr =>
        simp only [evalCic] at h ⊢
        cases hv : evalCic f env val with
        | outOfFuel => simp [hv] at h; exact absurd h.symm hne
        | ok vv =>
          rw [ih hv (by intro h'; cases h') hff']
          cases vv with
          | u64 v =>
            simp only [hv] at h ⊢
            cases ht : evalCic f env tokExpr with
            | outOfFuel => simp [ht] at h; exact absurd h.symm hne
            | _ =>
              rw [ih ht (by intro h'; cases h') hff']
              simpa [ht] using h
          | _ => simpa [hv] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih hv (by intro h'; cases h') hff']
          simpa [hv] using h
      | assertGuard cmp lhs rhs errCode tokExpr tokOutId body =>
        simp only [evalCic] at h ⊢
        cases hl : evalCic f env lhs with
        | outOfFuel => simp [hl] at h; exact absurd h.symm hne
        | ok vl =>
          rw [ih hl (by intro h'; cases h') hff']
          cases vl with
          | u64 lv =>
            simp only [hl] at h ⊢
            cases hr : evalCic f env rhs with
            | outOfFuel => simp [hr] at h; exact absurd h.symm hne
            | ok vr =>
              rw [ih hr (by intro h'; cases h') hff']
              cases vr with
              | u64 rv =>
                simp only [hr] at h ⊢
                cases ht : evalCic f env tokExpr with
                | outOfFuel => simp [ht] at h; exact absurd h.symm hne
                | ok vt =>
                  rw [ih ht (by intro h'; cases h') hff']
                  cases vt with
                  | mem m =>
                    simp only [ht] at h ⊢
                    cases hc : evalJcc64 cmp.toJmpCond lv rv with
                    | true =>
                      simp only [hc, ↓reduceIte] at h ⊢
                      exact ih h hne hff'
                    | false =>
                      simpa [hc] using h
                  | _ => simpa [ht] using h
                | abort _ _ | trap _ | typeError =>
                  rw [ih ht (by intro h'; cases h') hff']
                  simpa [ht] using h
              | _ => simpa [hr] using h
            | abort _ _ | trap _ | typeError =>
              rw [ih hr (by intro h'; cases h') hff']
              simpa [hr] using h
          | _ => simpa [hl] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih hl (by intro h'; cases h') hff']
          simpa [hl] using h
      | app _dom fn arg =>
        simp only [evalCic] at h ⊢
        cases ha : evalCic f env arg with
        | outOfFuel => simp [ha] at h; exact absurd h.symm hne
        | ok vArg =>
          rw [ih ha (by intro h'; cases h') hff']
          simp only [ha] at h ⊢
          cases hf : evalCic f env fn with
          | outOfFuel => simp [hf] at h; exact absurd h.symm hne
          | ok vf =>
            rw [ih hf (by intro h'; cases h') hff']
            cases vf with
            | clos cenv x _ body =>
              simp only [hf] at h ⊢
              exact ih h hne hff'
            | _ => simpa [hf] using h
          | abort _ _ | trap _ | typeError =>
            rw [ih hf (by intro h'; cases h') hff']
            simpa [hf] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih ha (by intro h'; cases h') hff']
          simpa [ha] using h
      | letE x _dom rhs body =>
        simp only [evalCic] at h ⊢
        cases hr : evalCic f env rhs with
        | outOfFuel => simp [hr] at h; exact absurd h.symm hne
        | ok vr =>
          rw [ih hr (by intro h'; cases h') hff']
          simp only [hr] at h ⊢
          exact ih h hne hff'
        | abort _ _ | trap _ | typeError =>
          rw [ih hr (by intro h'; cases h') hff']
          simpa [hr] using h
      | letState xVal xTok rhs body =>
        simp only [evalCic] at h ⊢
        cases hr : evalCic f env rhs with
        | outOfFuel => simp [hr] at h; exact absurd h.symm hne
        | ok vr =>
          rw [ih hr (by intro h'; cases h') hff']
          cases vr with
          | state v m =>
            simp only [hr] at h ⊢
            exact ih h hne hff'
          | _ => simpa [hr] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih hr (by intro h'; cases h') hff']
          simpa [hr] using h
      | ite _ cond t fB =>
        simp only [evalCic] at h ⊢
        cases hc : evalCic f env cond with
        | outOfFuel => simp [hc] at h; exact absurd h.symm hne
        | ok vc =>
          rw [ih hc (by intro h'; cases h') hff']
          cases vc with
          | bool b =>
            simp only [hc] at h ⊢
            cases b <;> simpa using ih h hne hff'
          | _ => simpa [hc] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih hc (by intro h'; cases h') hff']
          simpa [hc] using h
      | casesSum _ scrut xL bodyL xR bodyR =>
        simp only [evalCic] at h ⊢
        cases hs : evalCic f env scrut with
        | outOfFuel => simp [hs] at h; exact absurd h.symm hne
        | ok vs =>
          rw [ih hs (by intro h'; cases h') hff']
          cases vs with
          | sum isR u =>
            simp only [hs] at h ⊢
            cases isR <;> exact ih h hne hff'
          | _ => simpa [hs] using h
        | abort _ _ | trap _ | typeError =>
          rw [ih hs (by intro h'; cases h') hff']
          simpa [hs] using h

theorem applyCicArgs_fuel_mono :
    ∀ {fuel fuel' : Nat} {v : CicVal} {args : List CicVal} {res : CicOutcome},
      applyCicArgs fuel v args = res →
      res ≠ .outOfFuel →
      fuel ≤ fuel' →
      applyCicArgs fuel' v args = res := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' v args res h hne _
    cases args with
    | nil => simpa [applyCicArgs] using h
    | cons _ _ => simp [applyCicArgs] at h; exact absurd h.symm hne
  | succ f ih =>
    intro fuel' v args res h hne hle
    cases args with
    | nil => simpa [applyCicArgs] using h
    | cons a rest =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        have hff' : f ≤ f' := by omega
        cases v with
        | clos cenv x dom body =>
          simp only [applyCicArgs] at h ⊢
          cases hb : evalCic f (CicEnv.set cenv x a) body with
          | outOfFuel => simp [hb] at h; exact absurd h.symm hne
          | ok v' =>
            rw [evalCic_fuel_mono hb (by intro h'; cases h') hff']
            simp only [hb] at h ⊢
            exact ih h hne hff'
          | abort _ _ | trap _ | typeError =>
            rw [evalCic_fuel_mono hb (by intro h'; cases h') hff']
            simpa [hb] using h
        | _ => simpa [applyCicArgs] using h

/-! ### 4. Pure Total ANF + QTT + `Prop`-Erasure Compiler (`lowerCicToLcnf`) -/

/-- Compiled ANF value representation in `Trjitt.Lcnf`:
    - `Sort 0` (`Prop`)        ↦ `.erased` (QTT `.zero`, 0 regs, 0 insns)
    - `Sort 1` (`u64`/`bool`)  ↦ `.scalar a` (1 `.many` `LcnfArg`)
    - `Sort 1` (`mem`)         ↦ `.memTok` (linear token tracked explicitly by `curTok : Nat`)
    - `Sort 1` (`pairU64`)     ↦ `.pair fst snd` (2 `.many` `LcnfArg`s)
    - `Sort 1` (`sumU64`)      ↦ `.sum tag payload` (2 `.many` `LcnfArg`s)
    - `Sort 1` (`stateU64`)    ↦ `.state val` (1 `.many` `LcnfArg` + explicit `tokOut : Nat`) -/
inductive LoweredVal where
  | erased
  | scalar (a : LcnfArg)
  | memTok
  | pair   (fst snd : LcnfArg)
  | sum    (tag payload : LcnfArg)
  | state  (val : LcnfArg)
  deriving Repr, DecidableEq, Inhabited

def LoweredVal.asScalar : LoweredVal → LcnfArg
  | .scalar a => a
  | _         => .erased

def LoweredVal.asPair : LoweredVal → LcnfArg × LcnfArg
  | .pair a b => (a, b)
  | _         => (.erased, .erased)

def LoweredVal.asSum : LoweredVal → LcnfArg × LcnfArg
  | .sum t p => (t, p)
  | _        => (.erased, .erased)

def LoweredVal.asStateVal : LoweredVal → LcnfArg
  | .state v => v
  | _        => .erased

/-- Compile-time finite-map environment (`O(log D)` balanced `Std.TreeMap`, zero heap closure
    chains) mapping pure DSL variable IDs to lowered ANF representations. -/
structure CicCompileEnv where
  map : Std.TreeMap Nat LoweredVal compare

instance : Inhabited CicCompileEnv := ⟨⟨∅⟩⟩

def CicCompileEnv.empty : CicCompileEnv := ⟨∅⟩

@[inline] def CicCompileEnv.get (cenv : CicCompileEnv) (k : Nat) : Option LoweredVal :=
  cenv.map[k]?

instance : CoeFun CicCompileEnv (fun _ => Nat → Option LoweredVal) := ⟨CicCompileEnv.get⟩

@[inline] def CicCompileEnv.set (cenv : CicCompileEnv) (x : Nat) (lv : LoweredVal) : CicCompileEnv :=
  ⟨cenv.map.insert x lv⟩

@[simp] theorem CicCompileEnv.empty_apply (k : Nat) : CicCompileEnv.empty k = none :=
  Std.TreeMap.getElem?_emptyc

@[simp] theorem CicCompileEnv.set_apply (cenv : CicCompileEnv) (x k : Nat) (lv : LoweredVal) :
    (cenv.set x lv) k = if k == x then some lv else cenv k := by
  change (cenv.map.insert x lv)[k]? = if k == x then some lv else cenv.map[k]?
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = x
  · subst h
    have hc : compare k k = Ordering.eq := (nat_compare_eq_iff k k).mpr rfl
    simp only [hc, ↓reduceIte, beq_self_eq_true]
  · have hc : compare x k ≠ Ordering.eq := fun heq => h ((nat_compare_eq_iff x k).mp heq).symm
    simp only [hc, ↓reduceIte, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true]

@[simp] theorem CicCompileEnv.set_self (cenv : CicCompileEnv) (x : Nat) (lv : LoweredVal) :
    (cenv.set x lv) x = some lv := by
  simp [CicCompileEnv.set_apply]

@[simp] theorem CicCompileEnv.set_ne (cenv : CicCompileEnv) (x k : Nat) (lv : LoweredVal)
    (h : k ≠ x) : (cenv.set x lv) k = cenv k := by
  simp [CicCompileEnv.set_apply, beq_eq_false_iff_ne.mpr h]

/-- Allocate fresh join-point parameters `(params, jpVal, jpTok, nextId')` for a base
    `CicSort`, always carrying exactly one `.one` linear state token parameter `jpTok`
    so every emitted `jpDecl` satisfies `Trjitt.Lcnf.checkJpParams`. -/
def allocJpParams (s : CicSort) (nextId : Nat) :
    List LcnfParam × LoweredVal × Nat × Nat :=
  match s with
  | .prop =>
    ([⟨nextId, .zero⟩, ⟨nextId + 1, .one⟩], .erased, nextId + 1, nextId + 2)
  | .data .u64 | .data .bool =>
    ([⟨nextId, .many⟩, ⟨nextId + 1, .one⟩], .scalar (.var nextId), nextId + 1, nextId + 2)
  | .data .mem =>
    ([⟨nextId, .one⟩], .memTok, nextId, nextId + 1)
  | .data .pairU64 =>
    ([⟨nextId, .many⟩, ⟨nextId + 1, .many⟩, ⟨nextId + 2, .one⟩],
      .pair (.var nextId) (.var (nextId + 1)), nextId + 2, nextId + 3)
  | .data .sumU64 =>
    ([⟨nextId, .many⟩, ⟨nextId + 1, .many⟩, ⟨nextId + 2, .one⟩],
      .sum (.var nextId) (.var (nextId + 1)), nextId + 2, nextId + 3)
  | .data .stateU64 =>
    ([⟨nextId, .many⟩, ⟨nextId + 1, .one⟩],
      .state (.var nextId), nextId + 1, nextId + 2)

/-- Pack a lowered branch result `(lv, tokOut)` into join-point jump arguments matching
    `allocJpParams s`. -/
def packJpArgs (s : CicSort) (lv : LoweredVal) (tokOut : Nat) : List LcnfArg :=
  match s with
  | .prop => [.erased, .var tokOut]
  | .data .u64 | .data .bool => [lv.asScalar, .var tokOut]
  | .data .mem => [.var tokOut]
  | .data .pairU64 =>
    let (a, b) := lv.asPair
    [a, b, .var tokOut]
  | .data .sumU64 =>
    let (t, p) := lv.asSum
    [t, p, .var tokOut]
  | .data .stateU64 => [lv.asStateVal, .var tokOut]

/-- Erasure policy for the compiler:
    - `.soundPropOnly`: ONLY `Sort 0` (`CicSort.prop`) is marked `LcnfQty.zero` / `.erased`
      (our verified compiler!).
    - `.buggyEraseDataToErased`: Fordism bug variant 1 — mistakenly marks `Sort 1` `u64`
      binders as `LcnfQty.zero` + `.erased`.
    - `.buggyCollapseDataToZero`: Fordism bug variant 2 — mistakenly collapses erased
      `Sort 1` `u64` binders to a single canonical inhabitant `0` (mirroring `Sort 1`
      proof irrelevance). -/
inductive ErasurePolicy where
  | soundPropOnly
  | buggyEraseDataToErased
  | buggyCollapseDataToZero
  deriving Repr, DecidableEq, Inhabited

/-- Pure, total (`0 MetaM`, `0 partial`, structurally recursive on `e : CicExpr`) CPS/Krivine
    ANF + QTT + `Prop`-erasure compiler from `CicExpr` into `Trjitt.Lcnf.LcnfCode`. -/
def lowerCont (pol : ErasurePolicy) (e : CicExpr)
    (cenv : CicCompileEnv) (curTok : Nat) (argStack : List LoweredVal)
    (nextId nextJp : Nat)
    (cont : LoweredVal → Nat → Nat → Nat → LcnfCode) : LcnfCode :=
  match e with
  | .var id =>
    cont ((cenv id).getD .memTok) curTok nextId nextJp
  | .litU64 v =>
    cont (.scalar (.litU64 v)) curTok nextId nextJp
  | .litBool b =>
    cont (.scalar (.litU64 (if b then 1 else 0))) curTok nextId nextJp
  | .proofWitness _ _ =>
    .letVal ⟨nextId, .zero⟩ .erasedProof
      (cont .erased curTok (nextId + 1) nextJp)
  | .primOp op lhs rhs =>
    lowerCont pol lhs cenv curTok [] nextId nextJp fun vL tok1 nid1 njp1 =>
      lowerCont pol rhs cenv tok1 [] nid1 njp1 fun vR tok2 nid2 njp2 =>
        .letVal ⟨nid2, .many⟩ (.primOp op vL.asScalar vR.asScalar)
          (cont (.scalar (.var nid2)) tok2 (nid2 + 1) njp2)
  | .cmpOp cmp lhs rhs =>
    lowerCont pol lhs cenv curTok [] nextId nextJp fun vL tok1 nid1 njp1 =>
      lowerCont pol rhs cenv tok1 [] nid1 njp1 fun vR tok2 nid2 njp2 =>
        .letVal ⟨nid2, .many⟩ (.primOp cmp.toPrimOp vL.asScalar vR.asScalar)
          (cont (.scalar (.var nid2)) tok2 (nid2 + 1) njp2)
  | .mkPair a b =>
    lowerCont pol a cenv curTok [] nextId nextJp fun vA tok1 nid1 njp1 =>
      lowerCont pol b cenv tok1 [] nid1 njp1 fun vB tok2 nid2 njp2 =>
        cont (.pair vA.asScalar vB.asScalar) tok2 nid2 njp2
  | .fst p =>
    lowerCont pol p cenv curTok [] nextId nextJp fun vP tok1 nid1 njp1 =>
      cont (.scalar vP.asPair.1) tok1 nid1 njp1
  | .snd p =>
    lowerCont pol p cenv curTok [] nextId nextJp fun vP tok1 nid1 njp1 =>
      cont (.scalar vP.asPair.2) tok1 nid1 njp1
  | .inl v =>
    lowerCont pol v cenv curTok [] nextId nextJp fun vV tok1 nid1 njp1 =>
      cont (.sum (.litU64 0) vV.asScalar) tok1 nid1 njp1
  | .inr v =>
    lowerCont pol v cenv curTok [] nextId nextJp fun vV tok1 nid1 njp1 =>
      cont (.sum (.litU64 1) vV.asScalar) tok1 nid1 njp1
  | .memLoad w addr off tokExpr =>
    lowerCont pol addr cenv curTok [] nextId nextJp fun vAddr tok1 nid1 njp1 =>
      lowerCont pol tokExpr cenv tok1 [] nid1 njp1 fun _ tok2 nid2 njp2 =>
        .letMemLoad ⟨nid2, .many⟩ ⟨nid2 + 1, .one⟩ w vAddr.asScalar off (.var tok2)
          (cont (.state (.var nid2)) (nid2 + 1) (nid2 + 2) njp2)
  | .memStore w addr off val tokExpr =>
    lowerCont pol addr cenv curTok [] nextId nextJp fun vAddr tok1 nid1 njp1 =>
      lowerCont pol val cenv tok1 [] nid1 njp1 fun vVal tok2 nid2 njp2 =>
        lowerCont pol tokExpr cenv tok2 [] nid2 njp2 fun _ tok3 nid3 njp3 =>
          .letMemStore ⟨nid3, .one⟩ w vAddr.asScalar off vVal.asScalar (.var tok3)
            (cont .memTok nid3 (nid3 + 1) njp3)
  | .mkState val tokExpr =>
    lowerCont pol val cenv curTok [] nextId nextJp fun vVal tok1 nid1 njp1 =>
      lowerCont pol tokExpr cenv tok1 [] nid1 njp1 fun _ tok2 nid2 njp2 =>
        cont (.state vVal.asScalar) tok2 nid2 njp2
  | .abortWith errCode tokExpr =>
    lowerCont pol tokExpr cenv curTok [] nextId nextJp fun _ tok1 _ _ =>
      .abortWith errCode (.var tok1)
  | .assertGuard cmp lhs rhs errCode tokExpr _tokOutId body =>
    lowerCont pol lhs cenv curTok [] nextId nextJp fun vL tok1 nid1 njp1 =>
      lowerCont pol rhs cenv tok1 [] nid1 njp1 fun vR tok2 nid2 njp2 =>
        lowerCont pol tokExpr cenv tok2 [] nid2 njp2 fun _ tok3 nid3 njp3 =>
          .assertGuard cmp.toJmpCond vL.asScalar vR.asScalar errCode (.var tok3)
            (lowerCont pol body cenv tok3 argStack nid3 njp3 cont)
  | .lam x dom body =>
    match argStack with
    | [] => .abortWith 0xDEAD (.var curTok)
    | argVal :: restStack =>
      match dom with
      | .prop =>
        .letVal ⟨nextId, .zero⟩ .erasedProof
          (lowerCont pol body (cenv.set x .erased) curTok restStack (nextId + 1) nextJp cont)
      | .data .mem =>
        lowerCont pol body cenv curTok restStack nextId nextJp cont
      | .data .u64 =>
        match pol with
        | .soundPropOnly =>
          lowerCont pol body (cenv.set x argVal) curTok restStack nextId nextJp cont
        | .buggyEraseDataToErased =>
          .letVal ⟨nextId, .zero⟩ .erasedProof
            (lowerCont pol body (cenv.set x .erased) curTok restStack (nextId + 1) nextJp cont)
        | .buggyCollapseDataToZero =>
          .letVal ⟨nextId, .zero⟩ .erasedProof
            (lowerCont pol body (cenv.set x (.scalar (.litU64 0))) curTok restStack (nextId + 1) nextJp cont)
      | .data _ =>
        lowerCont pol body (cenv.set x argVal) curTok restStack nextId nextJp cont
  | .app dom fn arg =>
    match dom with
    | .prop =>
      -- `Sort 0` proof argument is completely erased (0 computational instructions emitted!).
      lowerCont pol fn cenv curTok (.erased :: argStack) nextId nextJp cont
    | .data _ =>
      lowerCont pol arg cenv curTok [] nextId nextJp fun argVal tok1 nid1 njp1 =>
        lowerCont pol fn cenv tok1 (argVal :: argStack) nid1 njp1 cont
  | .letE x dom rhs body =>
    match dom with
    | .prop =>
      .letVal ⟨nextId, .zero⟩ .erasedProof
        (lowerCont pol body (cenv.set x .erased) curTok argStack (nextId + 1) nextJp cont)
    | .data .mem =>
      lowerCont pol rhs cenv curTok [] nextId nextJp fun _ tok1 nid1 njp1 =>
        lowerCont pol body cenv tok1 argStack nid1 njp1 cont
    | .data .u64 =>
      match pol with
      | .soundPropOnly =>
        lowerCont pol rhs cenv curTok [] nextId nextJp fun rhsVal tok1 nid1 njp1 =>
          lowerCont pol body (cenv.set x rhsVal) tok1 argStack nid1 njp1 cont
      | .buggyEraseDataToErased =>
        .letVal ⟨nextId, .zero⟩ .erasedProof
          (lowerCont pol body (cenv.set x .erased) curTok argStack (nextId + 1) nextJp cont)
      | .buggyCollapseDataToZero =>
        .letVal ⟨nextId, .zero⟩ .erasedProof
          (lowerCont pol body (cenv.set x (.scalar (.litU64 0))) curTok argStack (nextId + 1) nextJp cont)
    | .data _ =>
      lowerCont pol rhs cenv curTok [] nextId nextJp fun rhsVal tok1 nid1 njp1 =>
        lowerCont pol body (cenv.set x rhsVal) tok1 argStack nid1 njp1 cont
  | .letState xVal _xTok rhs body =>
    lowerCont pol rhs cenv curTok [] nextId nextJp fun rhsVal tok1 nid1 njp1 =>
      lowerCont pol body (cenv.set xVal (.scalar rhsVal.asStateVal)) tok1 argStack nid1 njp1 cont
  | .ite resSort cond t f =>
    lowerCont pol cond cenv curTok [] nextId nextJp fun vCond tok1 nid1 njp1 =>
      let jpId := njp1
      let (jpParams, jpVal, jpTok, nid2) := allocJpParams resSort nid1
      let njp2 := njp1 + 1
      let jpBody := cont jpVal jpTok nid2 njp2
      let jmpCont := fun v tok _ _ => .jmp jpId (packJpArgs resSort v tok)
      let tCode := lowerCont pol t cenv tok1 argStack nid2 njp2 jmpCont
      let fCode := lowerCont pol f cenv tok1 argStack nid2 njp2 jmpCont
      .jpDecl jpId jpParams jpBody
        (.ifCond .ne vCond.asScalar (.litU64 0) tCode fCode)
  | .casesSum resSort scrut xL bodyL xR bodyR =>
    lowerCont pol scrut cenv curTok [] nextId nextJp fun vScrut tok1 nid1 njp1 =>
      let (tagArg, payArg) := vScrut.asSum
      let jpId := njp1
      let (jpParams, jpVal, jpTok, nid2) := allocJpParams resSort nid1
      let njp2 := njp1 + 1
      let jpBody := cont jpVal jpTok nid2 njp2
      let jmpCont := fun v tok _ _ => .jmp jpId (packJpArgs resSort v tok)
      let lCode := lowerCont pol bodyL (cenv.set xL (.scalar payArg)) tok1 argStack nid2 njp2 jmpCont
      let rCode := lowerCont pol bodyR (cenv.set xR (.scalar payArg)) tok1 argStack nid2 njp2 jmpCont
      .jpDecl jpId jpParams jpBody
        (.casesTag tagArg [(0, lCode)] rCode)
termination_by structural e

/-- Entry compiler lowering a state-returning `CicExpr` (`ty = .base (.data .stateU64)`)
    into a closed `Trjitt.Lcnf.LcnfCode` block. -/
def lowerCicToLcnfWithPolicy (pol : ErasurePolicy)
    (cenv : CicCompileEnv) (tokId : Nat) (nextId : Nat) (e : CicExpr) : LcnfCode :=
  lowerCont pol e cenv tokId [] nextId 0 fun lv tokOut _ _ =>
    .ret lv.asStateVal (.var tokOut)

/-- Canonical sound ANF + QTT + `Sort 0` `Prop`-erasure compiler (`CicExpr → LcnfCode`). -/
def lowerCicToLcnf (cenv : CicCompileEnv) (tokId : Nat) (nextId : Nat) (e : CicExpr) : LcnfCode :=
  lowerCicToLcnfWithPolicy .soundPropOnly cenv tokId nextId e

/-- Typed rejection errors for top-level `lowerCicFun` parameter lowering (replacing silent
    parameter dropping with explicit `Except` diagnostics). -/
inductive CicFunParamError where
  | duplicateParamId     (id : Nat)
  | unsupportedParamSort (id : Nat) (s : CicSort)
  | invalidMemTokenCount (count : Nat)
  | tokIdMismatch        (expected actual : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Strict upper bound `1 + max_i id_i` over all parameter IDs so unpacked compound
    `.pairU64`/`.sumU64` scalar IDs never collide with explicit parameters. -/
def maxParamIdPlusOne : List (Nat × CicSort) → Nat
  | [] => 0
  | (id, _) :: rest => max (id + 1) (maxParamIdPlusOne rest)

/-- Build the intuitionistic `CicCtx` corresponding to a top-level parameter list
    (binding every pure `Sort 0` / `Sort 1` parameter and omitting linear `.data .mem`). -/
def buildCicCtx : List (Nat × CicSort) → CicCtx
  | [] => CicCtx.empty
  | (id, s) :: rest =>
    let Γ := buildCicCtx rest
    if s.isPure then Γ.set id s else Γ

/-- Lower top-level `(id, sort)` parameters into `(lcnfParams, cenv, nextFreshId)`:
    - `.prop` ↦ `⟨id, .zero⟩` + `.erased`
    - `.data .mem` ↦ `⟨id, .one⟩` (linear `GuestMem` token)
    - `.data .u64 | .data .bool` ↦ `⟨id, .many⟩` + `.scalar (.var id)`
    - `.data .pairU64` ↦ two fresh `.many` params `⟨nid, .many⟩, ⟨nid + 1, .many⟩` + `.pair`
    - `.data .sumU64` ↦ two fresh `.many` params `⟨nid, .many⟩, ⟨nid + 1, .many⟩` + `.sum`
    - `.data .stateU64` ↦ explicitly rejected via `.error (.unsupportedParamSort id _)`
      (never silently dropped!). -/
def buildCicFunParamsAux (freshId : Nat) :
    List (Nat × CicSort) → Except CicFunParamError (List LcnfParam × CicCompileEnv × Nat)
  | [] => .ok ([], CicCompileEnv.empty, freshId)
  | (id, s) :: rest => do
    let (ps, cenv, nid) ← buildCicFunParamsAux freshId rest
    match s with
    | .prop =>
      return (⟨id, .zero⟩ :: ps, cenv.set id .erased, nid)
    | .data .mem =>
      return (⟨id, .one⟩ :: ps, cenv, nid)
    | .data .u64 | .data .bool =>
      return (⟨id, .many⟩ :: ps, cenv.set id (.scalar (.var id)), nid)
    | .data .pairU64 =>
      return (⟨nid, .many⟩ :: ⟨nid + 1, .many⟩ :: ps,
        cenv.set id (.pair (.var nid) (.var (nid + 1))), nid + 2)
    | .data .sumU64 =>
      return (⟨nid, .many⟩ :: ⟨nid + 1, .many⟩ :: ps,
        cenv.set id (.sum (.var nid) (.var (nid + 1))), nid + 2)
    | .data .stateU64 =>
      throw (.unsupportedParamSort id (.data .stateU64))

/-- Validate duplicate parameter IDs and lower all top-level function parameters. -/
def buildCicFunParams (params : List (Nat × CicSort)) :
    Except CicFunParamError (List LcnfParam × CicCompileEnv × Nat) := do
  if !noDupNat (params.map Prod.fst) then
    throw (.duplicateParamId (params.head?.map Prod.fst |>.getD 0))
  buildCicFunParamsAux (maxParamIdPlusOne params) params

/-- Lower a top-level DSL function `(name, params, tokId, body)` into a quantitative
    `Trjitt.Lcnf.LcnfFun`, checking parameter uniqueness, compound parameter support,
    and exact single-token `tokId` linearity. -/
def lowerCicFun (name : String) (params : List (Nat × CicSort)) (tokId : Nat)
    (body : CicExpr) : Except CicFunParamError LcnfFun := do
  let (lparams, cenv, nextId) ← buildCicFunParams params
  match lparams.filter (fun p => p.qty == .one) with
  | [p] =>
    if p.id != tokId then
      throw (.tokIdMismatch tokId p.id)
    else
      let nextId' := max (tokId + 1) nextId
      return {
        name
        params := lparams
        body := lowerCicToLcnf cenv tokId nextId' body
      }
  | ms => throw (.invalidMemTokenCount ms.length)

/-! ### 5. Universal Linear-Token & QTT Preservation (`lowerCicToLcnf_checkLinearToken`) -/

/-- Well-formedness of a lowered value against `(manyVars, s)`. -/
def LoweredValWf (manyVars : List Nat) : CicSort → LoweredVal → Prop
  | .prop, _ => True
  | .data .u64, .scalar a => checkManyArg manyVars a = true
  | .data .bool, .scalar a => checkManyArg manyVars a = true
  | .data .mem, _ => True
  | .data .pairU64, .pair a b => checkManyArg manyVars a = true ∧ checkManyArg manyVars b = true
  | .data .sumU64, .sum t p => checkManyArg manyVars t = true ∧ checkManyArg manyVars p = true
  | .data .stateU64, .state v => checkManyArg manyVars v = true
  | _, _ => False

/-- Well-formedness of `cenv` against `(Γ, manyVars, curTok, nextId)`. -/
def CompileEnvWf (Γ : CicCtx) (cenv : CicCompileEnv)
    (manyVars : List Nat) (curTok nextId : Nat) : Prop :=
  curTok < nextId ∧
  curTok ∉ manyVars ∧
  (∀ id ∈ manyVars, id < nextId) ∧
  (∀ x s, Γ x = some s → s.isPure = true →
    ∃ lv, cenv x = some lv ∧ LoweredValWf manyVars s lv)

/-- Well-formedness of the compile-time Krivine argument stack against a `CicTy`. -/
inductive ArgStackWf (manyVars : List Nat) : CicTy → List LoweredVal → Prop where
  | base {s} : ArgStackWf manyVars (.base s) []
  | pi {dom cod lv rest} :
      LoweredValWf manyVars dom lv →
      ArgStackWf manyVars cod rest →
      ArgStackWf manyVars (.pi dom cod) (lv :: rest)

private theorem checkManyArg_mono {m1 m2 : List Nat} (hsub : ∀ id ∈ m1, id ∈ m2)
    {a : LcnfArg} (ha : checkManyArg m1 a = true) : checkManyArg m2 a = true := by
  cases a with
  | var id =>
    simp only [checkManyArg, list_contains_true_iff] at ha ⊢
    exact hsub id ha
  | litU64 _ => rfl
  | erased => simp [checkManyArg] at ha

private theorem loweredValWf_mono {m1 m2 : List Nat} (hsub : ∀ id ∈ m1, id ∈ m2)
    {s : CicSort} {lv : LoweredVal} (hwf : LoweredValWf m1 s lv) : LoweredValWf m2 s lv := by
  cases s with
  | prop => trivial
  | data dty =>
    cases dty with
    | mem => trivial
    | u64 | bool | stateU64 =>
      cases lv <;> simp only [LoweredValWf] at hwf ⊢
      exact checkManyArg_mono hsub hwf
    | pairU64 | sumU64 =>
      cases lv <;> simp only [LoweredValWf] at hwf ⊢
      exact ⟨checkManyArg_mono hsub hwf.1, checkManyArg_mono hsub hwf.2⟩

private theorem argStackWf_mono {m1 m2 : List Nat} (hsub : ∀ id ∈ m1, id ∈ m2)
    {ty : CicTy} {stk : List LoweredVal} (hwf : ArgStackWf m1 ty stk) :
    ArgStackWf m2 ty stk := by
  induction hwf with
  | base => exact .base
  | pi hlv _ ih => exact .pi (loweredValWf_mono hsub hlv) ih

private theorem compileEnvWf_step {Γ : CicCtx} {cenv : CicCompileEnv}
    {m1 m2 : List Nat} {t1 t2 nid1 nid2 : Nat}
    (hwf : CompileEnvWf Γ cenv m1 t1 nid1)
    (hsub : ∀ id ∈ m1, id ∈ m2)
    (ht2 : t2 < nid2) (hnot2 : t2 ∉ m2) (hlt2 : ∀ id ∈ m2, id < nid2) :
    CompileEnvWf Γ cenv m2 t2 nid2 := by
  obtain ⟨_, _, _, hΓ⟩ := hwf
  refine ⟨ht2, hnot2, hlt2, fun x s hx hp => ?_⟩
  obtain ⟨lv, hcx, hlv⟩ := hΓ x s hx hp
  exact ⟨lv, hcx, loweredValWf_mono hsub hlv⟩

private theorem compileEnvWf_set {Γ : CicCtx} {cenv : CicCompileEnv}
    {manyVars : List Nat} {curTok nextId x : Nat} {s : CicSort} {lv : LoweredVal}
    (hwf : CompileEnvWf Γ cenv manyVars curTok nextId)
    (hlv : LoweredValWf manyVars s lv) :
    CompileEnvWf (Γ.set x s) (cenv.set x lv) manyVars curTok nextId := by
  obtain ⟨h1, h2, h3, h4⟩ := hwf
  refine ⟨h1, h2, h3, fun y sy hy hp => ?_⟩
  by_cases hxy : y = x
  · subst hxy
    simp only [CicCtx.set_self, Option.some.injEq] at hy
    subst hy
    exact ⟨lv, by simp, hlv⟩
  · rw [CicCtx.set_ne _ _ _ _ hxy] at hy
    rw [CicCompileEnv.set_ne _ _ _ _ hxy]
    exact h4 y sy hy hp

private theorem allocJpParams_spec (s : CicSort) (manyVars : List Nat) (nextId : Nat)
    (hlt : ∀ id ∈ manyVars, id < nextId) :
    let (params, jpVal, jpTok, nid2) := allocJpParams s nextId
    checkJpParams manyVars params = some jpTok ∧
    jpTok < nid2 ∧
    jpTok ∉ manyParamIds params ++ manyVars ∧
    (∀ id ∈ manyParamIds params ++ manyVars, id < nid2) ∧
    LoweredValWf (manyParamIds params ++ manyVars) s jpVal ∧
    (∀ m' tok' lv, LoweredValWf m' s lv →
      checkJpArgs m' tok' params (packJpArgs s lv tok') = true) := by
  have hnot_ge : ∀ k, nextId ≤ k → k ∉ manyVars := fun k hk hm => by
    have := hlt k hm; omega
  have hnot0 : nextId ∉ manyVars := hnot_ge nextId (Nat.le_refl _)
  have hnot1 : nextId + 1 ∉ manyVars := hnot_ge (nextId + 1) (by omega)
  have hnot2 : nextId + 2 ∉ manyVars := hnot_ge (nextId + 2) (by omega)
  have hnc0 : manyVars.contains nextId = false := list_contains_false_iff.mpr hnot0
  have hnc1 : manyVars.contains (nextId + 1) = false := list_contains_false_iff.mpr hnot1
  have hnc2 : manyVars.contains (nextId + 2) = false := list_contains_false_iff.mpr hnot2
  have hne01 : (nextId == nextId + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hne02 : (nextId == nextId + 2) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hne12 : (nextId + 1 == nextId + 2) = false := beq_eq_false_iff_ne.mpr (by omega)
  cases s with
  | prop =>
    simp only [allocJpParams, checkJpParams, noDupNat, List.map_cons, List.map_nil,
      List.contains_cons, List.contains_nil, uniqueOneParamId?, List.filter_cons, List.filter_nil,
      manyParamIds, manyParams, List.all_cons, List.all_nil, hnc0, hnc1, hne01,
      show (LcnfQty.zero == LcnfQty.one) = false by decide,
      show (LcnfQty.one == LcnfQty.one) = true by decide,
      show (LcnfQty.zero == LcnfQty.many) = false by decide,
      show (LcnfQty.one == LcnfQty.many) = false by decide,
      Bool.or_false, Bool.not_false, Bool.and_true, Bool.true_and, ↓reduceIte, List.nil_append]
    refine ⟨rfl, by omega, hnot1, fun id hid => Nat.lt_trans (hlt id hid) (by omega), trivial, ?_⟩
    intro m' tok' lv _
    simp [packJpArgs, checkJpArgs, checkOneArg]
  | data dty =>
    cases dty with
    | u64 | bool =>
      simp only [allocJpParams, checkJpParams, noDupNat, List.map_cons, List.map_nil,
        List.contains_cons, List.contains_nil, uniqueOneParamId?, List.filter_cons, List.filter_nil,
        manyParamIds, manyParams, List.all_cons, List.all_nil, hnc1, hne01,
        show (LcnfQty.many == LcnfQty.one) = false by decide,
        show (LcnfQty.one == LcnfQty.one) = true by decide,
        show (LcnfQty.many == LcnfQty.many) = true by decide,
        show (LcnfQty.one == LcnfQty.many) = false by decide,
        Bool.or_false, Bool.not_false, Bool.and_true, Bool.true_and, ↓reduceIte,
        List.cons_append, List.nil_append]
      refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
      · simp [hnot1]
      · intro id hid
        rcases List.mem_cons.mp hid with rfl | hid'
        · omega
        · exact Nat.lt_trans (hlt id hid') (by omega)
      · simp [LoweredValWf, checkManyArg]
      · intro m' tok' lv hlv
        cases lv <;> simp only [LoweredValWf] at hlv
        simp [packJpArgs, LoweredVal.asScalar, checkJpArgs, checkOneArg, hlv]
    | mem =>
      simp only [allocJpParams, checkJpParams, noDupNat, List.map_cons, List.map_nil,
        List.contains_nil, uniqueOneParamId?, List.filter_cons, List.filter_nil,
        manyParamIds, manyParams, List.all_cons, List.all_nil, hnc0,
        show (LcnfQty.one == LcnfQty.one) = true by decide,
        show (LcnfQty.one == LcnfQty.many) = false by decide,
        Bool.not_false, Bool.and_true, Bool.true_and, ↓reduceIte, List.nil_append]
      refine ⟨trivial, by omega, hnot0, fun id hid => Nat.lt_trans (hlt id hid) (by omega), trivial, ?_⟩
      intro m' tok' lv _
      simp [packJpArgs, checkJpArgs, checkOneArg]
    | pairU64 | sumU64 =>
      simp only [allocJpParams, checkJpParams, noDupNat, List.map_cons, List.map_nil,
        List.contains_cons, List.contains_nil, uniqueOneParamId?, List.filter_cons, List.filter_nil,
        manyParamIds, manyParams, List.all_cons, List.all_nil, hnc2, hne01, hne02, hne12,
        show (LcnfQty.many == LcnfQty.one) = false by decide,
        show (LcnfQty.one == LcnfQty.one) = true by decide,
        show (LcnfQty.many == LcnfQty.many) = true by decide,
        show (LcnfQty.one == LcnfQty.many) = false by decide,
        Bool.or_false, Bool.not_false, Bool.and_true, Bool.true_and, ↓reduceIte,
        List.cons_append, List.nil_append]
      refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
      · simp [hnot2]
      · intro id hid
        rcases List.mem_cons.mp hid with rfl | hid'
        · omega
        · rcases List.mem_cons.mp hid' with rfl | hid''
          · omega
          · exact Nat.lt_trans (hlt id hid'') (by omega)
      · simp [LoweredValWf, checkManyArg]
      · intro m' tok' lv hlv
        cases lv <;> simp only [LoweredValWf] at hlv
        simp [packJpArgs, LoweredVal.asPair, LoweredVal.asSum, checkJpArgs, checkOneArg, hlv.1, hlv.2]
    | stateU64 =>
      simp only [allocJpParams, checkJpParams, noDupNat, List.map_cons, List.map_nil,
        List.contains_cons, List.contains_nil, uniqueOneParamId?, List.filter_cons, List.filter_nil,
        manyParamIds, manyParams, List.all_cons, List.all_nil, hnc1, hne01,
        show (LcnfQty.many == LcnfQty.one) = false by decide,
        show (LcnfQty.one == LcnfQty.one) = true by decide,
        show (LcnfQty.many == LcnfQty.many) = true by decide,
        show (LcnfQty.one == LcnfQty.many) = false by decide,
        Bool.or_false, Bool.not_false, Bool.and_true, Bool.true_and, ↓reduceIte,
        List.cons_append, List.nil_append]
      refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
      · simp [hnot1]
      · intro id hid
        rcases List.mem_cons.mp hid with rfl | hid'
        · omega
        · exact Nat.lt_trans (hlt id hid') (by omega)
      · simp [LoweredValWf, checkManyArg]
      · intro m' tok' lv hlv
        cases lv <;> simp only [LoweredValWf] at hlv
        simp [packJpArgs, LoweredVal.asStateVal, checkJpArgs, checkOneArg, hlv]

/-- Universal linearity & QTT well-formedness preservation for `lowerCont .soundPropOnly`:
    every well-typed `CicExpr` compiles into an `LcnfCode` passing `checkQttLinearCode`. -/
theorem lowerCont_checkQttLinear :
    ∀ (e : CicExpr) {Γ : CicCtx} {liveTok : Option Nat} {allowTrap : Bool} {ty : CicTy},
      CicHasType Γ liveTok allowTrap e ty →
      ∀ {cenv : CicCompileEnv} {manyVars : List Nat} {curTok nextId nextJp : Nat}
        {jpSigs : List JpSig} {argStack : List LoweredVal}
        {cont : LoweredVal → Nat → Nat → Nat → LcnfCode},
        CompileEnvWf Γ cenv manyVars curTok nextId →
        ArgStackWf manyVars ty argStack →
        (∀ m' tok' nid' njp' lv,
          (∀ id ∈ manyVars, id ∈ m') →
          tok' < nid' → tok' ∉ m' → (∀ id ∈ m', id < nid') →
          LoweredValWf m' ty.resultSort lv →
          checkQttLinearCode m' tok' jpSigs (cont lv tok' nid' njp') = true) →
        checkQttLinearCode manyVars curTok jpSigs
          (lowerCont .soundPropOnly e cenv curTok argStack nextId nextJp cont) = true := by
  intro e
  induction e with
  | var id =>
    intro Γ liveTok allowTrap ty hty cenv manyVars curTok nextId nextJp jpSigs argStack cont
      hce hstk hcont
    cases hty with
    | varPure hΓ hp =>
      cases hstk
      obtain ⟨lv, hcid, hlv⟩ := hce.2.2.2 id _ hΓ hp
      simp only [lowerCont, hcid, Option.getD_some]
      exact hcont manyVars curTok nextId nextJp lv (fun _ h => h) hce.1 hce.2.1 hce.2.2.1 hlv
    | varMem =>
      cases hstk
      simp only [lowerCont]
      exact hcont manyVars curTok nextId nextJp ((cenv id).getD .memTok)
        (fun _ h => h) hce.1 hce.2.1 hce.2.2.1 trivial
  | litU64 v =>
    intro _ _ _ _ hty _ manyVars curTok nextId nextJp _ _ _ hce hstk hcont
    cases hty; cases hstk
    exact hcont manyVars curTok nextId nextJp (.scalar (.litU64 v))
      (fun _ h => h) hce.1 hce.2.1 hce.2.2.1 rfl
  | litBool b =>
    intro _ _ _ _ hty _ manyVars curTok nextId nextJp _ _ _ hce hstk hcont
    cases hty; cases hstk
    exact hcont manyVars curTok nextId nextJp (.scalar (.litU64 (if b then 1 else 0)))
      (fun _ h => h) hce.1 hce.2.1 hce.2.2.1 rfl
  | proofWitness tag deps =>
    intro _ _ _ _ hty _ manyVars curTok nextId nextJp _ _ _ hce hstk hcont
    cases hty; cases hstk
    have hnotM : nextId ∉ manyVars := fun hm => by have := hce.2.2.1 nextId hm; omega
    have hneTok : nextId ≠ curTok := by have := hce.1; omega
    simp only [lowerCont, checkQttLinearCode, checkZeroRhs, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', list_contains_false_iff, bne_iff_ne, ne_eq]
    refine ⟨⟨hnotM, hneTok⟩, ?_⟩
    exact hcont manyVars curTok (nextId + 1) nextJp .erased (fun _ h => h)
      (by have := hce.1; omega) hce.2.1 (fun id hid => Nat.lt_trans (hce.2.2.1 id hid) (by omega))
      trivial
  | primOp op l r ihl ihr =>
    intro Γ liveTok allowTrap ty hty cenv manyVars curTok nextId nextJp jpSigs argStack cont
      hce hstk hcont
    cases hty with
    | primOp _ hl hr =>
      cases hstk
      simp only [lowerCont]
      refine ihl hl hce .base ?_
      intro m1 tok1 nid1 njp1 vL hsub1 htok1 hnot1 hlt1 hlvL
      refine ihr hr (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) .base ?_
      intro m2 tok2 nid2 njp2 vR hsub2 htok2 hnot2 hlt2 hlvR
      cases vL <;> simp only [CicTy.resultSort, LoweredValWf] at hlvL <;> try exact False.elim hlvL
      cases vR <;> simp only [CicTy.resultSort, LoweredValWf] at hlvR <;> try exact False.elim hlvR
      simp only [checkQttLinearCode, checkManyRhs, LoweredVal.asScalar, Bool.and_eq_true,
        bne_iff_ne, ne_eq]
      refine ⟨⟨⟨checkManyArg_mono hsub2 hlvL, hlvR⟩, by omega⟩, ?_⟩
      refine hcont (nid2 :: m2) tok2 (nid2 + 1) njp2 (.scalar (.var nid2))
        (fun id hid => List.mem_cons_of_mem _ (hsub2 id (hsub1 id hid)))
        (by omega) ?_ ?_ (by simp [CicTy.resultSort, LoweredValWf, checkManyArg])
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm'
        · omega
        · exact hnot2 hm'
      · intro id hid; rcases List.mem_cons.mp hid with rfl | hid'
        · omega
        · exact Nat.lt_trans (hlt2 id hid') (by omega)
  | cmpOp cmp l r ihl ihr =>
    intro Γ liveTok allowTrap ty hty cenv manyVars curTok nextId nextJp jpSigs argStack cont
      hce hstk hcont
    cases hty with
    | cmpOp hl hr =>
      cases hstk
      simp only [lowerCont]
      refine ihl hl hce .base ?_
      intro m1 tok1 nid1 njp1 vL hsub1 htok1 hnot1 hlt1 hlvL
      refine ihr hr (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) .base ?_
      intro m2 tok2 nid2 njp2 vR hsub2 htok2 hnot2 hlt2 hlvR
      cases vL <;> simp only [CicTy.resultSort, LoweredValWf] at hlvL <;> try exact False.elim hlvL
      cases vR <;> simp only [CicTy.resultSort, LoweredValWf] at hlvR <;> try exact False.elim hlvR
      simp only [checkQttLinearCode, checkManyRhs, LoweredVal.asScalar, Bool.and_eq_true,
        bne_iff_ne, ne_eq]
      refine ⟨⟨⟨checkManyArg_mono hsub2 hlvL, hlvR⟩, by omega⟩, ?_⟩
      refine hcont (nid2 :: m2) tok2 (nid2 + 1) njp2 (.scalar (.var nid2))
        (fun id hid => List.mem_cons_of_mem _ (hsub2 id (hsub1 id hid)))
        (by omega) ?_ ?_ (by simp [CicTy.resultSort, LoweredValWf, checkManyArg])
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm'
        · omega
        · exact hnot2 hm'
      · intro id hid; rcases List.mem_cons.mp hid with rfl | hid'
        · omega
        · exact Nat.lt_trans (hlt2 id hid') (by omega)
  | mkPair a b iha ihb =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | mkPair ha hb =>
      cases hstk
      simp only [lowerCont]
      refine iha ha hce .base ?_
      intro m1 tok1 nid1 njp1 vA hsub1 htok1 hnot1 hlt1 hlvA
      refine ihb hb (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) .base ?_
      intro m2 tok2 nid2 njp2 vB hsub2 htok2 hnot2 hlt2 hlvB
      cases vA <;> simp only [CicTy.resultSort, LoweredValWf] at hlvA <;> try exact False.elim hlvA
      cases vB <;> simp only [CicTy.resultSort, LoweredValWf] at hlvB <;> try exact False.elim hlvB
      exact hcont m2 tok2 nid2 njp2 (.pair _ _)
        (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2
        ⟨checkManyArg_mono hsub2 hlvA, hlvB⟩
  | fst p ihp =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | fst hp =>
      cases hstk
      simp only [lowerCont]
      refine ihp hp hce .base ?_
      intro m1 tok1 nid1 njp1 vP hsub1 htok1 hnot1 hlt1 hlvP
      cases vP <;> simp only [CicTy.resultSort, LoweredValWf] at hlvP <;> try exact False.elim hlvP
      exact hcont m1 tok1 nid1 njp1 (.scalar _) hsub1 htok1 hnot1 hlt1 hlvP.1
  | snd p ihp =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | snd hp =>
      cases hstk
      simp only [lowerCont]
      refine ihp hp hce .base ?_
      intro m1 tok1 nid1 njp1 vP hsub1 htok1 hnot1 hlt1 hlvP
      cases vP <;> simp only [CicTy.resultSort, LoweredValWf] at hlvP <;> try exact False.elim hlvP
      exact hcont m1 tok1 nid1 njp1 (.scalar _) hsub1 htok1 hnot1 hlt1 hlvP.2
  | inl v ihv =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | inl hv =>
      cases hstk
      simp only [lowerCont]
      refine ihv hv hce .base ?_
      intro m1 tok1 nid1 njp1 vV hsub1 htok1 hnot1 hlt1 hlvV
      cases vV <;> simp only [CicTy.resultSort, LoweredValWf] at hlvV <;> try exact False.elim hlvV
      exact hcont m1 tok1 nid1 njp1 (.sum (.litU64 0) _) hsub1 htok1 hnot1 hlt1 ⟨rfl, hlvV⟩
  | inr v ihv =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | inr hv =>
      cases hstk
      simp only [lowerCont]
      refine ihv hv hce .base ?_
      intro m1 tok1 nid1 njp1 vV hsub1 htok1 hnot1 hlt1 hlvV
      cases vV <;> simp only [CicTy.resultSort, LoweredValWf] at hlvV <;> try exact False.elim hlvV
      exact hcont m1 tok1 nid1 njp1 (.sum (.litU64 1) _) hsub1 htok1 hnot1 hlt1 ⟨rfl, hlvV⟩
  | memLoad w addr off tokExpr iha iht =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | memLoad ha ht =>
      cases hstk
      simp only [lowerCont]
      refine iha ha hce .base ?_
      intro m1 tok1 nid1 njp1 vA hsub1 htok1 hnot1 hlt1 hlvA
      cases vA <;> simp only [CicTy.resultSort, LoweredValWf] at hlvA <;> try exact False.elim hlvA
      refine iht ht (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) .base ?_
      intro m2 tok2 nid2 njp2 _ hsub2 htok2 hnot2 hlt2 _
      have hnot_nid2p1 : nid2 + 1 ∉ m2 := fun hm => by have := hlt2 _ hm; omega
      have hneVT : nid2 ≠ nid2 + 1 := by omega
      simp only [checkQttLinearCode, LoweredVal.asScalar, checkOneArg, beq_self_eq_true,
        bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true', list_contains_false_iff]
      refine ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hneVT⟩, checkManyArg_mono hsub2 hlvA⟩, trivial⟩, hnot_nid2p1⟩, ?_⟩
      refine hcont (nid2 :: m2) (nid2 + 1) (nid2 + 2) njp2 (.state (.var nid2))
        (fun id hid => List.mem_cons_of_mem _ (hsub2 id (hsub1 id hid)))
        (by omega) ?_ ?_ (by simp [CicTy.resultSort, LoweredValWf, checkManyArg])
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm'
        · omega
        · exact hnot_nid2p1 hm'
      · intro id hid; rcases List.mem_cons.mp hid with rfl | hid'
        · omega
        · exact Nat.lt_trans (hlt2 id hid') (by omega)
  | memStore w addr off val tokExpr iha ihv iht =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | memStore ha hv ht =>
      cases hstk
      simp only [lowerCont]
      refine iha ha hce .base ?_
      intro m1 tok1 nid1 njp1 vA hsub1 htok1 hnot1 hlt1 hlvA
      cases vA <;> simp only [CicTy.resultSort, LoweredValWf] at hlvA <;> try exact False.elim hlvA
      refine ihv hv (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) .base ?_
      intro m2 tok2 nid2 njp2 vV hsub2 htok2 hnot2 hlt2 hlvV
      cases vV <;> simp only [CicTy.resultSort, LoweredValWf] at hlvV <;> try exact False.elim hlvV
      refine iht ht (compileEnvWf_step hce (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2) .base ?_
      intro m3 tok3 nid3 njp3 _ hsub3 htok3 hnot3 hlt3 _
      have hnot_nid3 : nid3 ∉ m3 := fun hm => by have := hlt3 _ hm; omega
      simp only [checkQttLinearCode, LoweredVal.asScalar, checkOneArg, beq_self_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', list_contains_false_iff]
      refine ⟨⟨⟨⟨⟨trivial, checkManyArg_mono (fun id hid => hsub3 id (hsub2 id hid)) hlvA⟩,
        checkManyArg_mono hsub3 hlvV⟩, trivial⟩, hnot_nid3⟩, ?_⟩
      exact hcont m3 nid3 (nid3 + 1) njp3 .memTok
        (fun id hid => hsub3 id (hsub2 id (hsub1 id hid)))
        (by omega) hnot_nid3 (fun id hid => Nat.lt_trans (hlt3 id hid) (by omega)) trivial
  | mkState val tokExpr ihv iht =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | mkState hv ht =>
      cases hstk
      simp only [lowerCont]
      refine ihv hv hce .base ?_
      intro m1 tok1 nid1 njp1 vV hsub1 htok1 hnot1 hlt1 hlvV
      cases vV <;> simp only [CicTy.resultSort, LoweredValWf] at hlvV <;> try exact False.elim hlvV
      refine iht ht (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) .base ?_
      intro m2 tok2 nid2 njp2 _ hsub2 htok2 hnot2 hlt2 _
      exact hcont m2 tok2 nid2 njp2 (.state _)
        (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2 (checkManyArg_mono hsub2 hlvV)
  | abortWith errCode tokExpr iht =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk _
    cases hty with
    | abortWith ht =>
      cases hstk
      simp only [lowerCont]
      refine iht ht hce .base ?_
      intro m1 tok1 _ _ _ _ _ _ _ _
      simp [checkQttLinearCode, checkOneArg]
  | assertGuard cmp lhs rhs errCode tokExpr tokOutId body ihl ihr iht ihb =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | assertGuard _ hl hr ht hb =>
      simp only [lowerCont]
      refine ihl hl hce .base ?_
      intro m1 tok1 nid1 njp1 vL hsub1 htok1 hnot1 hlt1 hlvL
      cases vL <;> simp only [CicTy.resultSort, LoweredValWf] at hlvL <;> try exact False.elim hlvL
      refine ihr hr (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) .base ?_
      intro m2 tok2 nid2 njp2 vR hsub2 htok2 hnot2 hlt2 hlvR
      cases vR <;> simp only [CicTy.resultSort, LoweredValWf] at hlvR <;> try exact False.elim hlvR
      refine iht ht (compileEnvWf_step hce (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2) .base ?_
      intro m3 tok3 nid3 njp3 _ hsub3 htok3 hnot3 hlt3 _
      have hsub123 : ∀ id, id ∈ _ → id ∈ m3 := fun id hid => hsub3 id (hsub2 id (hsub1 id hid))
      simp only [checkQttLinearCode, LoweredVal.asScalar, checkOneArg, beq_self_eq_true,
        Bool.and_eq_true]
      refine ⟨⟨⟨checkManyArg_mono (fun id hid => hsub3 id (hsub2 id hid)) hlvL,
        checkManyArg_mono hsub3 hlvR⟩, trivial⟩, ?_⟩
      refine ihb hb (compileEnvWf_step hce hsub123 htok3 hnot3 hlt3)
        (argStackWf_mono hsub123 hstk) ?_
      intro m4 tok4 nid4 njp4 lv hsub4 htok4 hnot4 hlt4 hlv4
      exact hcont m4 tok4 nid4 njp4 lv (fun id hid => hsub4 id (hsub123 id hid)) htok4 hnot4 hlt4 hlv4
  | lam x dom body ihb =>
    intro _ _ _ _ hty _ manyVars curTok nextId nextJp _ argStack _ hce hstk hcont
    cases hty with
    | lamPure hp _ hb =>
      cases hstk with
      | pi hlv hstk' =>
        cases dom with
        | prop =>
          have hnotM : nextId ∉ manyVars := fun hm => by have := hce.2.2.1 nextId hm; omega
          have hneTok : nextId ≠ curTok := by have := hce.1; omega
          simp only [lowerCont, checkQttLinearCode, checkZeroRhs, Bool.true_and,
            Bool.and_eq_true, Bool.not_eq_true', list_contains_false_iff, bne_iff_ne, ne_eq]
          refine ⟨⟨hnotM, hneTok⟩, ?_⟩
          have hce' := compileEnvWf_set (x := x) (s := .prop) (lv := .erased)
            (compileEnvWf_step (t2 := curTok) (nid2 := nextId + 1) hce (fun _ h => h)
              (by have := hce.1; omega) hce.2.1
              (fun id hid => Nat.lt_trans (hce.2.2.1 id hid) (by omega))) trivial
          exact ihb hb hce' hstk' hcont
        | data dty =>
          cases dty <;> simp [CicSort.isPure, CicDataTy.isPure] at hp
          all_goals
            simp only [lowerCont]
            exact ihb hb (compileEnvWf_set hce hlv) hstk' hcont
    | lamMem _ hb =>
      cases hstk with
      | pi _ hstk' =>
        simp only [lowerCont]
        exact ihb hb hce hstk' hcont
  | app dom fn arg ihf iha =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | appProp _ hf =>
      simp only [lowerCont]
      exact ihf hf hce (.pi trivial hstk) hcont
    | appPureData _ ha hf =>
      simp only [lowerCont]
      refine iha ha hce .base ?_
      intro m1 tok1 nid1 njp1 vA hsub1 htok1 hnot1 hlt1 hlvA
      refine ihf hf (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1)
        (.pi hlvA (argStackWf_mono hsub1 hstk)) ?_
      intro m2 tok2 nid2 njp2 lv hsub2 htok2 hnot2 hlt2 hlv2
      exact hcont m2 tok2 nid2 njp2 lv (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2 hlv2
    | appMem ha hf =>
      simp only [lowerCont]
      refine iha ha hce .base ?_
      intro m1 tok1 nid1 njp1 vA hsub1 htok1 hnot1 hlt1 hlvA
      refine ihf hf (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1)
        (.pi hlvA (argStackWf_mono hsub1 hstk)) ?_
      intro m2 tok2 nid2 njp2 lv hsub2 htok2 hnot2 hlt2 hlv2
      exact hcont m2 tok2 nid2 njp2 lv (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2 hlv2
  | letE x dom rhs body ihr ihb =>
    intro _ _ _ _ hty _ manyVars curTok nextId nextJp _ _ _ hce hstk hcont
    cases hty with
    | letProp _ _ hb =>
      have hnotM : nextId ∉ manyVars := fun hm => by have := hce.2.2.1 nextId hm; omega
      have hneTok : nextId ≠ curTok := by have := hce.1; omega
      simp only [lowerCont, checkQttLinearCode, checkZeroRhs, Bool.true_and,
        Bool.and_eq_true, Bool.not_eq_true', list_contains_false_iff, bne_iff_ne, ne_eq]
      refine ⟨⟨hnotM, hneTok⟩, ?_⟩
      have hce' := compileEnvWf_set (x := x) (s := .prop) (lv := .erased)
        (compileEnvWf_step (t2 := curTok) (nid2 := nextId + 1) hce (fun _ h => h)
          (by have := hce.1; omega) hce.2.1
          (fun id hid => Nat.lt_trans (hce.2.2.1 id hid) (by omega))) trivial
      exact ihb hb hce' hstk hcont
    | @letPureData _ _ _ _ dty _ _ _ hp _ hr hb =>
      cases dty <;> simp [CicDataTy.isPure] at hp
      all_goals
        simp only [lowerCont]
        refine ihr hr hce .base ?_
        intro m1 tok1 nid1 njp1 vR hsub1 htok1 hnot1 hlt1 hlvR
        refine ihb hb (compileEnvWf_set (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) hlvR)
          (argStackWf_mono hsub1 hstk) ?_
        intro m2 tok2 nid2 njp2 lv hsub2 htok2 hnot2 hlt2 hlv2
        exact hcont m2 tok2 nid2 njp2 lv (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2 hlv2
    | letMem _ hr hb =>
      simp only [lowerCont]
      refine ihr hr hce .base ?_
      intro m1 tok1 nid1 njp1 _ hsub1 htok1 hnot1 hlt1 _
      refine ihb hb (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1)
        (argStackWf_mono hsub1 hstk) ?_
      intro m2 tok2 nid2 njp2 lv hsub2 htok2 hnot2 hlt2 hlv2
      exact hcont m2 tok2 nid2 njp2 lv (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2 hlv2
  | letState xVal xTok rhs body ihr ihb =>
    intro _ _ _ _ hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | letState _ _ hr hb =>
      simp only [lowerCont]
      refine ihr hr hce .base ?_
      intro m1 tok1 nid1 njp1 vR hsub1 htok1 hnot1 hlt1 hlvR
      cases vR <;> simp only [CicTy.resultSort, LoweredValWf] at hlvR <;> try exact False.elim hlvR
      refine ihb hb
        (compileEnvWf_set (s := .data .u64) (lv := .scalar _)
          (compileEnvWf_step hce hsub1 htok1 hnot1 hlt1) hlvR)
        (argStackWf_mono hsub1 hstk) ?_
      intro m2 tok2 nid2 njp2 lv hsub2 htok2 hnot2 hlt2 hlv2
      exact hcont m2 tok2 nid2 njp2 lv (fun id hid => hsub2 id (hsub1 id hid)) htok2 hnot2 hlt2 hlv2
  | ite resSort cond t f ihc iht ihf =>
    intro _ _ _ ty hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | ite hres hc ht hf =>
      subst hres
      simp only [lowerCont]
      refine ihc hc hce .base ?_
      intro m1 tok1 nid1 njp1 vC hsub1 htok1 hnot1 hlt1 hlvC
      cases vC <;> simp only [CicTy.resultSort, LoweredValWf] at hlvC <;> try exact False.elim hlvC
      have hspec := allocJpParams_spec ty.resultSort m1 nid1 hlt1
      rcases hall : allocJpParams ty.resultSort nid1 with ⟨jpParams, jpVal, jpTok, nid2⟩
      simp only [hall] at hspec ⊢
      obtain ⟨hckJp, hjpTokLt, hjpTokNot, hjpLt, hjpLv, hjpArgs⟩ := hspec
      have hnid_le : nid1 ≤ nid2 := by
        cases hrt : ty.resultSort with
        | prop => simp [hrt, allocJpParams] at hall; rcases hall with ⟨_, _, _, rfl⟩; omega
        | data dty => cases dty <;> (simp [hrt, allocJpParams] at hall; rcases hall with ⟨_, _, _, rfl⟩; omega)
      simp only [checkQttLinearCode, hckJp, LoweredVal.asScalar, checkManyArg,
        Bool.and_eq_true, Bool.and_true]
      refine ⟨?_, ⟨⟨hlvC, ?_⟩, ?_⟩⟩
      · exact hcont (manyParamIds jpParams ++ m1) jpTok nid2 (njp1 + 1) jpVal
          (fun id hid => List.mem_append_right _ (hsub1 id hid))
          hjpTokLt hjpTokNot hjpLt hjpLv
      · refine iht ht (compileEnvWf_step hce hsub1 (by omega) hnot1 (fun id hid => by have := hlt1 id hid; omega))
          (argStackWf_mono hsub1 hstk) ?_
        intro m2 tok2 nid2' njp2 lv _ _ _ _ hlv2
        simp only [checkQttLinearCode, List.find?, beq_self_eq_true]
        exact hjpArgs m2 tok2 lv hlv2
      · refine ihf hf (compileEnvWf_step hce hsub1 (by omega) hnot1 (fun id hid => by have := hlt1 id hid; omega))
          (argStackWf_mono hsub1 hstk) ?_
        intro m2 tok2 nid2' njp2 lv _ _ _ _ hlv2
        simp only [checkQttLinearCode, List.find?, beq_self_eq_true]
        exact hjpArgs m2 tok2 lv hlv2
  | casesSum resSort scrut xL bodyL xR bodyR ihs ihl ihr =>
    intro _ _ _ ty hty _ _ _ _ _ _ _ _ hce hstk hcont
    cases hty with
    | casesSum hres _ _ hs hl hr =>
      subst hres
      simp only [lowerCont]
      refine ihs hs hce .base ?_
      intro m1 tok1 nid1 njp1 vS hsub1 htok1 hnot1 hlt1 hlvS
      cases vS <;> simp only [CicTy.resultSort, LoweredValWf] at hlvS <;> try exact False.elim hlvS
      have hspec := allocJpParams_spec ty.resultSort m1 nid1 hlt1
      rcases hall : allocJpParams ty.resultSort nid1 with ⟨jpParams, jpVal, jpTok, nid2⟩
      simp only [hall] at hspec ⊢
      obtain ⟨hckJp, hjpTokLt, hjpTokNot, hjpLt, hjpLv, hjpArgs⟩ := hspec
      have hnid_le : nid1 ≤ nid2 := by
        cases hrt : ty.resultSort with
        | prop => simp [hrt, allocJpParams] at hall; rcases hall with ⟨_, _, _, rfl⟩; omega
        | data dty => cases dty <;> (simp [hrt, allocJpParams] at hall; rcases hall with ⟨_, _, _, rfl⟩; omega)
      simp only [checkQttLinearCode, checkQttLinearArms, hckJp, LoweredVal.asSum,
        Bool.and_eq_true, Bool.and_true]
      have hce1 : CompileEnvWf _ _ m1 tok1 nid2 :=
        compileEnvWf_step hce hsub1 (by omega) hnot1
          (fun id hid => by have := hlt1 id hid; omega)
      refine ⟨?_, ⟨⟨hlvS.1, ?_⟩, ?_⟩⟩
      · exact hcont (manyParamIds jpParams ++ m1) jpTok nid2 (njp1 + 1) jpVal
          (fun id hid => List.mem_append_right _ (hsub1 id hid))
          hjpTokLt hjpTokNot hjpLt hjpLv
      · refine ihl hl (compileEnvWf_set (s := .data .u64) (lv := .scalar _) hce1 hlvS.2)
          (argStackWf_mono hsub1 hstk) ?_
        intro m2 tok2 nid2' njp2 lv _ _ _ _ hlv2
        simp only [checkQttLinearCode, List.find?, beq_self_eq_true]
        exact hjpArgs m2 tok2 lv hlv2
      · refine ihr hr (compileEnvWf_set (s := .data .u64) (lv := .scalar _) hce1 hlvS.2)
          (argStackWf_mono hsub1 hstk) ?_
        intro m2 tok2 nid2' njp2 lv _ _ _ _ hlv2
        simp only [checkQttLinearCode, List.find?, beq_self_eq_true]
        exact hjpArgs m2 tok2 lv hlv2

/-- **Universal Linear State-Token Conservation Theorem (`lowerCicToLcnf_checkLinearToken`):**
    For ALL well-typed state-returning `CicExpr` programs `e`, the compiled `LcnfCode`
    returned by `lowerCicToLcnf` ALWAYS passes `Trjitt.Lcnf.checkLinearToken`! -/
theorem lowerCicToLcnf_checkLinearToken
    (e : CicExpr) {Γ : CicCtx} {liveTok : Option Nat}
    (hty : CicHasType Γ liveTok true e (.base (.data .stateU64)))
    {cenv : CicCompileEnv} {manyVars : List Nat} {tokId nextId : Nat}
    (hce : CompileEnvWf Γ cenv manyVars tokId nextId) :
    checkLinearToken tokId (lowerCicToLcnf cenv tokId nextId e) manyVars = true := by
  unfold checkLinearToken lowerCicToLcnf lowerCicToLcnfWithPolicy
  simp only [Bool.and_eq_true, Bool.not_eq_true', list_contains_false_iff]
  refine ⟨hce.2.1, ?_⟩
  refine lowerCont_checkQttLinear e hty hce .base ?_
  intro m' tok' _ _ lv _ _ _ _ hlv
  cases lv <;> simp only [CicTy.resultSort, LoweredValWf] at hlv <;> try exact False.elim hlv
  simp [checkQttLinearCode, LoweredVal.asStateVal, checkOneArg, hlv]

#trjitt_verify_axioms Trjitt.Lcnf.CicSound.lowerCicToLcnf_checkLinearToken

private theorem maxParamIdPlusOne_gt {params : List (Nat × CicSort)} {p : Nat × CicSort}
    (hp : p ∈ params) : p.1 < maxParamIdPlusOne params := by
  induction params with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [maxParamIdPlusOne]
    rcases List.mem_cons.mp hp with rfl | htl
    · omega
    · have := ih htl; omega

private theorem not_mem_manyParamIds_of_uniqueOne {ps : List LcnfParam} {tokId : Nat}
    (hnd : noDupNat (ps.map (·.id)) = true)
    (hfilt : ps.filter (fun p => p.qty == .one) = [⟨tokId, .one⟩]) :
    tokId ∉ manyParamIds ps := by
  intro hmem
  obtain ⟨q, hqMem, hqQty, hqId⟩ := mem_manyParamIds_iff.mp hmem
  have h1Mem : ⟨tokId, .one⟩ ∈ ps := by
    have : ⟨tokId, .one⟩ ∈ ps.filter (fun p => p.qty == .one) := by simp [hfilt]
    exact (List.mem_filter.mp this).1
  induction ps with
  | nil => cases hqMem
  | cons hd tl ih =>
    have ⟨hnotIn, hndTl⟩ := not_mem_of_noDupNat_cons hnd
    rcases List.mem_cons.mp h1Mem with h1hd | h1tl
    · rcases List.mem_cons.mp hqMem with hqhd | hqtl
      · subst h1hd; subst hqhd; cases hqQty
      · subst h1hd
        have : tokId ∈ tl.map (·.id) := List.mem_map.mpr ⟨q, hqtl, hqId⟩
        exact hnotIn this
    · rcases List.mem_cons.mp hqMem with hqhd | hqtl
      · subst hqhd
        have : q.id ∈ tl.map (·.id) := List.mem_map.mpr ⟨⟨tokId, .one⟩, h1tl, hqId.symm⟩
        exact hnotIn this
      · have hhdNotOne : (hd.qty == .one) = false := by
          cases hbo : (hd.qty == .one) with
          | false => rfl
          | true =>
            simp only [List.filter, hbo] at hfilt
            injection hfilt with hhdEq htlNil
            have h1InTl : ⟨tokId, .one⟩ ∈ tl.filter (fun p => p.qty == .one) :=
              List.mem_filter.mpr ⟨h1tl, rfl⟩
            rw [htlNil] at h1InTl; cases h1InTl
        simp only [List.filter, hhdNotOne] at hfilt
        exact ih hndTl hfilt (mem_manyParamIds_iff.mpr ⟨q, hqtl, hqQty, hqId⟩) hqtl h1tl

private theorem buildCicFunParamsAux_spec (freshId : Nat) :
    ∀ (params : List (Nat × CicSort)) (lparams : List LcnfParam) (cenv : CicCompileEnv) (nid : Nat),
      noDupNat (params.map Prod.fst) = true →
      (∀ p ∈ params, p.1 < freshId) →
      buildCicFunParamsAux freshId params = .ok (lparams, cenv, nid) →
      freshId ≤ nid ∧
      noDupNat (lparams.map (·.id)) = true ∧
      (∀ lp ∈ lparams, lp.id < nid ∧ (lp.id ∈ params.map Prod.fst ∨ freshId ≤ lp.id)) ∧
      (∀ x s, buildCicCtx params x = some s → s.isPure = true →
        ∃ lv, cenv x = some lv ∧ LoweredValWf (manyParamIds lparams) s lv)
  | [], lparams, cenv, nid, _, _, h => by
    simp only [buildCicFunParamsAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨Nat.le_refl _, rfl, (fun _ h => by cases h), (fun x s hctx _ => by
      simp [buildCicCtx] at hctx)⟩
  | (id, s) :: rest, lparams, cenv, nid, hnd, hlt, h => by
    have ⟨hidNotIn, hndRest⟩ := not_mem_of_noDupNat_cons hnd
    have hidLt : id < freshId := hlt (id, s) (List.mem_cons_self ..)
    have hltRest : ∀ p ∈ rest, p.1 < freshId := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    unfold buildCicFunParamsAux at h
    cases hrec : buildCicFunParamsAux freshId rest with
    | error err => simp [hrec, bind, Except.bind] at h
    | ok triple =>
      rcases triple with ⟨ps, cenv0, nid0⟩
      simp only [hrec, bind, Except.bind] at h
      obtain ⟨hge0, hnd0, hlp0, hctx0⟩ :=
        buildCicFunParamsAux_spec freshId rest ps cenv0 nid0 hndRest hltRest hrec
      have hidNotInPs : id ∉ ps.map (·.id) := by
        intro hm
        obtain ⟨lp, hlpMem, hlpId⟩ := List.mem_map.mp hm
        rcases (hlp0 lp hlpMem).2 with hInRest | hGeFresh
        · rw [hlpId] at hInRest; exact hidNotIn hInRest
        · omega
      have hnid0NotInPs : nid0 ∉ ps.map (·.id) := by
        intro hm
        obtain ⟨lp, hlpMem, hlpId⟩ := List.mem_map.mp hm
        have := (hlp0 lp hlpMem).1; omega
      have hnid1NotInPs : nid0 + 1 ∉ ps.map (·.id) := by
        intro hm
        obtain ⟨lp, hlpMem, hlpId⟩ := List.mem_map.mp hm
        have := (hlp0 lp hlpMem).1; omega
      cases s with
      | prop =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        refine ⟨hge0, ?_, ?_, ?_⟩
        · simp [noDupNat, hidNotInPs, hnd0]
        · intro lp hlp
          rcases List.mem_cons.mp hlp with rfl | htl
          · exact ⟨by dsimp only; omega, Or.inl (List.mem_cons_self ..)⟩
          · obtain ⟨ha, hb⟩ := hlp0 lp htl
            exact ⟨ha, hb.imp (List.mem_cons_of_mem _) (fun x => x)⟩
        · intro x s' hctx hpure
          simp only [buildCicCtx, CicSort.isPure, ↓reduceIte, CicCtx.set_apply] at hctx
          by_cases hx : x = id
          · subst hx
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx
            subst hctx
            exact ⟨.erased, by simp, trivial⟩
          · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at hctx
            obtain ⟨lv, hlv, hwf⟩ := hctx0 x s' hctx hpure
            exact ⟨lv, by simp [hx, hlv], by simpa [manyParamIds, manyParams] using hwf⟩
      | data dty =>
        cases dty with
        | mem =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨hge0, ?_, ?_, ?_⟩
          · simp [noDupNat, hidNotInPs, hnd0]
          · intro lp hlp
            rcases List.mem_cons.mp hlp with rfl | htl
            · exact ⟨by dsimp only; omega, Or.inl (List.mem_cons_self ..)⟩
            · obtain ⟨ha, hb⟩ := hlp0 lp htl
              exact ⟨ha, hb.imp (List.mem_cons_of_mem _) (fun x => x)⟩
          · intro x s' hctx hpure
            simp only [buildCicCtx, CicSort.isPure, CicDataTy.isPure, Bool.false_eq_true,
              ↓reduceIte] at hctx
            obtain ⟨lv, hlv, hwf⟩ := hctx0 x s' hctx hpure
            exact ⟨lv, hlv, by simpa [manyParamIds, manyParams] using hwf⟩
        | u64 =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨hge0, ?_, ?_, ?_⟩
          · simp [noDupNat, hidNotInPs, hnd0]
          · intro lp hlp
            rcases List.mem_cons.mp hlp with rfl | htl
            · exact ⟨by dsimp only; omega, Or.inl (List.mem_cons_self ..)⟩
            · obtain ⟨ha, hb⟩ := hlp0 lp htl
              exact ⟨ha, hb.imp (List.mem_cons_of_mem _) (fun x => x)⟩
          · intro x s' hctx hpure
            simp only [buildCicCtx, CicSort.isPure, CicDataTy.isPure, ↓reduceIte,
              CicCtx.set_apply] at hctx
            by_cases hx : x = id
            · subst hx
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx
              subst hctx
              exact ⟨.scalar (.var x), by simp,
                by simp [LoweredValWf, checkManyArg, manyParamIds, manyParams]⟩
            · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at hctx
              obtain ⟨lv, hlv, hwf⟩ := hctx0 x s' hctx hpure
              exact ⟨lv, by simp [hx, hlv],
                loweredValWf_mono (fun z hz => by simp [manyParamIds, manyParams] at hz ⊢; exact Or.inr hz) hwf⟩
        | bool =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨hge0, ?_, ?_, ?_⟩
          · simp [noDupNat, hidNotInPs, hnd0]
          · intro lp hlp
            rcases List.mem_cons.mp hlp with rfl | htl
            · exact ⟨by dsimp only; omega, Or.inl (List.mem_cons_self ..)⟩
            · obtain ⟨ha, hb⟩ := hlp0 lp htl
              exact ⟨ha, hb.imp (List.mem_cons_of_mem _) (fun x => x)⟩
          · intro x s' hctx hpure
            simp only [buildCicCtx, CicSort.isPure, CicDataTy.isPure, ↓reduceIte,
              CicCtx.set_apply] at hctx
            by_cases hx : x = id
            · subst hx
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx
              subst hctx
              exact ⟨.scalar (.var x), by simp,
                by simp [LoweredValWf, checkManyArg, manyParamIds, manyParams]⟩
            · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at hctx
              obtain ⟨lv, hlv, hwf⟩ := hctx0 x s' hctx hpure
              exact ⟨lv, by simp [hx, hlv],
                loweredValWf_mono (fun z hz => by simp [manyParamIds, manyParams] at hz ⊢; exact Or.inr hz) hwf⟩
        | pairU64 =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨by omega, ?_, ?_, ?_⟩
          · simp [noDupNat, hnid0NotInPs, hnid1NotInPs, hnd0]
          · intro lp hlp
            rcases List.mem_cons.mp hlp with rfl | hlp1
            · exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
            · rcases List.mem_cons.mp hlp1 with rfl | htl
              · exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
              · obtain ⟨ha, hb⟩ := hlp0 lp htl
                exact ⟨by omega, hb.imp (List.mem_cons_of_mem _) (fun x => x)⟩
          · intro x s' hctx hpure
            simp only [buildCicCtx, CicSort.isPure, CicDataTy.isPure, ↓reduceIte,
              CicCtx.set_apply] at hctx
            by_cases hx : x = id
            · subst hx
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx
              subst hctx
              exact ⟨.pair (.var nid0) (.var (nid0 + 1)), by simp,
                by simp [LoweredValWf, checkManyArg, manyParamIds, manyParams]⟩
            · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at hctx
              obtain ⟨lv, hlv, hwf⟩ := hctx0 x s' hctx hpure
              exact ⟨lv, by simp [hx, hlv],
                loweredValWf_mono (fun z hz => by simp [manyParamIds, manyParams] at hz ⊢; exact Or.inr (Or.inr hz)) hwf⟩
        | sumU64 =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨by omega, ?_, ?_, ?_⟩
          · simp [noDupNat, hnid0NotInPs, hnid1NotInPs, hnd0]
          · intro lp hlp
            rcases List.mem_cons.mp hlp with rfl | hlp1
            · exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
            · rcases List.mem_cons.mp hlp1 with rfl | htl
              · exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
              · obtain ⟨ha, hb⟩ := hlp0 lp htl
                exact ⟨by omega, hb.imp (List.mem_cons_of_mem _) (fun x => x)⟩
          · intro x s' hctx hpure
            simp only [buildCicCtx, CicSort.isPure, CicDataTy.isPure, ↓reduceIte,
              CicCtx.set_apply] at hctx
            by_cases hx : x = id
            · subst hx
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx
              subst hctx
              exact ⟨.sum (.var nid0) (.var (nid0 + 1)), by simp,
                by simp [LoweredValWf, checkManyArg, manyParamIds, manyParams]⟩
            · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at hctx
              obtain ⟨lv, hlv, hwf⟩ := hctx0 x s' hctx hpure
              exact ⟨lv, by simp [hx, hlv],
                loweredValWf_mono (fun z hz => by simp [manyParamIds, manyParams] at hz ⊢; exact Or.inr (Or.inr hz)) hwf⟩
        | stateU64 =>
          change Except.error _ = Except.ok _ at h; cases h

/-- **Universal Top-Level Function QTT + Linearity Theorem (`lowerCicFun_checkQttLinear`):**
    For ALL well-typed state-returning `CicExpr` bodies `body` over top-level parameters
    `params` (including `.prop`, `.mem`, `.u64`, `.bool`, `.pairU64`, and `.sumU64`),
    whenever `lowerCicFun name params tokId body = .ok f`, the resulting `Trjitt.Lcnf.LcnfFun`
    ALWAYS passes `Trjitt.Lcnf.checkQttLinearFun f = true`! -/
theorem lowerCicFun_checkQttLinear
    (name : String) (params : List (Nat × CicSort)) (tokId : Nat) (body : CicExpr)
    (f : LcnfFun)
    (hlow : lowerCicFun name params tokId body = .ok f)
    (hty : CicHasType (buildCicCtx params) (some tokId) true body (.base (.data .stateU64))) :
    checkQttLinearFun f = true := by
  unfold lowerCicFun buildCicFunParams at hlow
  cases hnd : noDupNat (params.map Prod.fst) with
  | false =>
    simp only [hnd, Bool.not_false, ↓reduceIte, bind, Except.bind] at hlow
    change Except.error _ = Except.ok _ at hlow; cases hlow
  | true =>
    simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hlow
    cases hbp : buildCicFunParamsAux (maxParamIdPlusOne params) params with
    | error err => simp [hbp] at hlow
    | ok triple =>
      rcases triple with ⟨lparams, cenv, nextId⟩
      simp only [hbp] at hlow
      obtain ⟨_, hndLp, hlpBound, hctxWf⟩ :=
        buildCicFunParamsAux_spec (maxParamIdPlusOne params) params lparams cenv nextId
          hnd (fun p hp => maxParamIdPlusOne_gt hp) hbp
      cases hfilt : lparams.filter (fun p => p.qty == .one) with
      | nil => simp [hfilt] at hlow
      | cons p rest =>
        cases rest with
        | cons _ _ => simp [hfilt] at hlow
        | nil =>
          simp only [hfilt] at hlow
          by_cases hpid : p.id = tokId
          · have hneq : (p.id != tokId) = false := by simp [hpid]
            simp only [hneq, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
              Except.ok.injEq] at hlow
            subst hlow
            have hpOne : p.qty = .one := by
              have : p ∈ lparams.filter (fun p => p.qty == .one) := by simp [hfilt]
              exact beq_iff_eq.mp (List.mem_filter.mp this).2
            have hpEq : p = ⟨tokId, .one⟩ := by cases p; simp only at hpid hpOne; subst hpid hpOne; rfl
            rw [hpEq] at hfilt
            have htokNotMany : tokId ∉ manyParamIds lparams :=
              not_mem_manyParamIds_of_uniqueOne hndLp hfilt
            have hce : CompileEnvWf (buildCicCtx params) cenv (manyParamIds lparams) tokId
                (max (tokId + 1) nextId) := by
              refine ⟨by omega, htokNotMany, ?_, hctxWf⟩
              intro id hid
              obtain ⟨q, hqMem, _, hqId⟩ := mem_manyParamIds_iff.mp hid
              have := (hlpBound q hqMem).1
              omega
            have hckTok := lowerCicToLcnf_checkLinearToken body hty hce
            unfold checkLinearToken at hckTok
            have hckCode : checkQttLinearCode (manyParamIds lparams) tokId []
                (lowerCicToLcnf cenv tokId (max (tokId + 1) nextId) body) = true :=
              (Bool.and_eq_true _ _ |>.mp hckTok).2
            unfold checkQttLinearFun uniqueOneParamId?
            simp [hndLp, hfilt, hckCode]
          · have hneq : (p.id != tokId) = true := by simp [hpid]
            simp [hneq] at hlow

#trjitt_verify_axioms Trjitt.Lcnf.CicSound.lowerCicFun_checkQttLinear

/-! ### 6. Universal CIC → LCNF Semantic Soundness (`lowerCicToLcnf_sound`) -/

/-- All `.many` variable IDs referenced inside a `LoweredVal` of sort `s` are strictly `< bound`. -/
def LoweredValBound (bound : Nat) : CicSort → LoweredVal → Prop
  | .prop, _ => True
  | .data .mem, _ => True
  | .data .u64, .scalar a => ∀ id, a = .var id → id < bound
  | .data .bool, .scalar a => ∀ id, a = .var id → id < bound
  | .data .pairU64, .pair a b =>
      (∀ id, a = .var id → id < bound) ∧ (∀ id, b = .var id → id < bound)
  | .data .sumU64, .sum t p =>
      (∀ id, t = .var id → id < bound) ∧ (∀ id, p = .var id → id < bound)
  | .data .stateU64, .state a => ∀ id, a = .var id → id < bound
  | _, _ => False

private theorem loweredValBound_mono {b1 b2 : Nat} (hle : b1 ≤ b2)
    {s : CicSort} {lv : LoweredVal} (hb : LoweredValBound b1 s lv) :
    LoweredValBound b2 s lv := by
  cases s with
  | prop => trivial
  | data dty =>
    cases dty with
    | mem => trivial
    | u64 | bool | stateU64 =>
      cases lv <;> simp only [LoweredValBound] at hb ⊢
      exact fun id hid => Nat.lt_of_lt_of_le (hb id hid) hle
    | pairU64 | sumU64 =>
      cases lv <;> simp only [LoweredValBound] at hb ⊢
      exact ⟨fun id hid => Nat.lt_of_lt_of_le (hb.1 id hid) hle,
             fun id hid => Nat.lt_of_lt_of_le (hb.2 id hid) hle⟩

private theorem evalArgU64_eq_of_agree {lenv1 lenv2 : LcnfEnv} {bound : Nat}
    (hag : ∀ id < bound, lenv2 id = lenv1 id) {a : LcnfArg}
    (hb : ∀ id, a = .var id → id < bound) :
    evalArgU64 lenv2 a = evalArgU64 lenv1 a := by
  cases a with
  | var id => simp [evalArgU64, evalArg, hag id (hb id rfl)]
  | litU64 _ | erased => rfl

/-- Exact runtime value correspondence between `CicVal` (in `evalCic`) and `LoweredVal`
    evaluated in `LcnfEnv` `lenv` with linear token `curTok`. -/
def ValRel (lenv : LcnfEnv) (curTok : Nat) : CicSort → CicVal → LoweredVal → Prop
  | .prop, .proof _, _ => True
  | .data .u64, .u64 v, .scalar a => evalArgU64 lenv a = some v
  | .data .bool, .bool b, .scalar a => evalArgU64 lenv a = some (if b then 1 else 0)
  | .data .mem, .mem m, _ => lenv curTok = some (.memTok m)
  | .data .pairU64, .pair a b, .pair la lb =>
      evalArgU64 lenv la = some a ∧ evalArgU64 lenv lb = some b
  | .data .sumU64, .sum isR v, .sum lt lp =>
      evalArgU64 lenv lt = some (if isR then 1 else 0) ∧ evalArgU64 lenv lp = some v
  | .data .stateU64, .state v m, .state la =>
      evalArgU64 lenv la = some v ∧ lenv curTok = some (.memTok m)
  | _, _, _ => False

private theorem valRel_frame {lenv1 lenv2 : LcnfEnv} {t1 t2 bound : Nat}
    (hag : ∀ id < bound, lenv2 id = lenv1 id)
    (hmem : ∀ m, lenv1 t1 = some (.memTok m) → lenv2 t2 = some (.memTok m))
    {s : CicSort} {v : CicVal} {lv : LoweredVal}
    (hb : LoweredValBound bound s lv)
    (hr : ValRel lenv1 t1 s v lv) :
    ValRel lenv2 t2 s v lv := by
  cases s with
  | prop => cases v <;> exact hr
  | data dty =>
    cases dty with
    | u64 =>
      cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      rwa [evalArgU64_eq_of_agree hag hb]
    | bool =>
      cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      rwa [evalArgU64_eq_of_agree hag hb]
    | mem =>
      cases v <;> simp only [ValRel] at hr ⊢
      exact hmem _ hr
    | pairU64 =>
      cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      rw [evalArgU64_eq_of_agree hag hb.1, evalArgU64_eq_of_agree hag hb.2]
      exact hr
    | sumU64 =>
      cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      rw [evalArgU64_eq_of_agree hag hb.1, evalArgU64_eq_of_agree hag hb.2]
      exact hr
    | stateU64 =>
      cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      exact ⟨by rw [evalArgU64_eq_of_agree hag hb]; exact hr.1, hmem _ hr.2⟩

private theorem valRel_pure_frame {lenv1 lenv2 : LcnfEnv} {t1 t2 bound : Nat}
    (hag : ∀ id < bound, lenv2 id = lenv1 id)
    {s : CicSort} (hp : s.isPure = true) {v : CicVal} {lv : LoweredVal}
    (hb : LoweredValBound bound s lv)
    (hr : ValRel lenv1 t1 s v lv) :
    ValRel lenv2 t2 s v lv := by
  cases s with
  | prop => cases v <;> exact hr
  | data dty =>
    cases dty <;> simp [CicSort.isPure, CicDataTy.isPure] at hp
    · cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      rwa [evalArgU64_eq_of_agree hag hb]
    · cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      rwa [evalArgU64_eq_of_agree hag hb]
    · cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      rw [evalArgU64_eq_of_agree hag hb.1, evalArgU64_eq_of_agree hag hb.2]
      exact hr
    · cases v <;> cases lv <;> simp only [ValRel, LoweredValBound] at hr hb ⊢
      rw [evalArgU64_eq_of_agree hag hb.1, evalArgU64_eq_of_agree hag hb.2]
      exact hr

/-- Runtime simulation relation between `(env, cenv, lenv)` at `(curTok, curMem, nextId)`. -/
def SimEnv (Γ : CicCtx) (liveTok : Option Nat) (env : CicEnv)
    (cenv : CicCompileEnv) (lenv : LcnfEnv) (curTok : Nat) (curMem : GuestMem)
    (nextId : Nat) : Prop :=
  curTok < nextId ∧
  lenv curTok = some (.memTok curMem) ∧
  (∀ x s, Γ x = some s → s.isPure = true →
    ∃ v lv, env x = some v ∧ cenv x = some lv ∧
      LoweredValBound nextId s lv ∧ ValRel lenv curTok s v lv) ∧
  (∀ tok, liveTok = some tok → env tok = some (.mem curMem))

private theorem simEnv_env_ext {Γ : CicCtx} {liveTok : Option Nat}
    {env1 env2 : CicEnv} {cenv : CicCompileEnv} {lenv : LcnfEnv}
    {tokId : Nat} {curMem : GuestMem} {nextId : Nat}
    (heq : ∀ k, env2 k = env1 k)
    (h : SimEnv Γ liveTok env1 cenv lenv tokId curMem nextId) :
    SimEnv Γ liveTok env2 cenv lenv tokId curMem nextId :=
  ⟨h.1, h.2.1,
    fun x s hΓ hp => by
      obtain ⟨v, lv, hv, hlv, hb, hrel⟩ := h.2.2.1 x s hΓ hp
      exact ⟨v, lv, (heq x).trans hv, hlv, hb, hrel⟩,
    fun tok ht => (heq tok).trans (h.2.2.2 tok ht)⟩

/-- Correspondence between CIC runtime argument stack `args` and compile-time `argStack`. -/
inductive ArgStackRel (lenv : LcnfEnv) (curTok nextId : Nat) :
    CicTy → List CicVal → List LoweredVal → Prop where
  | base {s} : ArgStackRel lenv curTok nextId (.base s) [] []
  | pi {dom cod v lv vs lvs} :
      LoweredValBound nextId dom lv →
      ValRel lenv curTok dom v lv →
      ArgStackRel lenv curTok nextId cod vs lvs →
      ArgStackRel lenv curTok nextId (.pi dom cod) (v :: vs) (lv :: lvs)

private theorem argStackRel_frame {lenv1 lenv2 : LcnfEnv} {t1 t2 nid1 nid2 : Nat}
    (hle : nid1 ≤ nid2)
    (hag : ∀ id < nid1, lenv2 id = lenv1 id)
    (hmem : ∀ m, lenv1 t1 = some (.memTok m) → lenv2 t2 = some (.memTok m))
    {ty : CicTy} {vs : List CicVal} {lvs : List LoweredVal}
    (h : ArgStackRel lenv1 t1 nid1 ty vs lvs) :
    ArgStackRel lenv2 t2 nid2 ty vs lvs := by
  induction h with
  | base => exact .base
  | pi hb hval _ ih =>
    exact .pi (loweredValBound_mono hle hb) (valRel_frame hag hmem hb hval) ih

private theorem argStackRel_pure_frame {lenv1 lenv2 : LcnfEnv} {t1 t2 nid1 nid2 : Nat}
    (hle : nid1 ≤ nid2)
    (hag : ∀ id < nid1, lenv2 id = lenv1 id)
    {ty : CicTy} (hnm : ty.noMemArg = true) {vs : List CicVal} {lvs : List LoweredVal}
    (h : ArgStackRel lenv1 t1 nid1 ty vs lvs) :
    ArgStackRel lenv2 t2 nid2 ty vs lvs := by
  induction h with
  | base => exact .base
  | pi hb hval _ ih =>
    simp only [CicTy.noMemArg, Bool.and_eq_true] at hnm
    exact .pi (loweredValBound_mono hle hb) (valRel_pure_frame hag hnm.1 hb hval) (ih hnm.2)

private theorem simEnv_frame {Γ : CicCtx} {liveTok : Option Nat}
    {env : CicEnv} {cenv : CicCompileEnv} {lenv1 lenv2 : LcnfEnv}
    {t1 t2 nid1 nid2 : Nat} {m : GuestMem}
    (hsim : SimEnv Γ liveTok env cenv lenv1 t1 m nid1)
    (hle : nid1 ≤ nid2)
    (hag : ∀ id < nid1, lenv2 id = lenv1 id)
    (ht2 : t2 < nid2)
    (hmem2 : lenv2 t2 = some (.memTok m)) :
    SimEnv Γ liveTok env cenv lenv2 t2 m nid2 := by
  obtain ⟨_, _, hΓ, htok⟩ := hsim
  refine ⟨ht2, hmem2, fun x s hx hp => ?_, htok⟩
  obtain ⟨v, lv, hex, hcx, hb, hrel⟩ := hΓ x s hx hp
  exact ⟨v, lv, hex, hcx, loweredValBound_mono hle hb, valRel_pure_frame hag hp hb hrel⟩

private theorem simEnv_dropTok {Γ : CicCtx} {liveTok : Option Nat}
    {env : CicEnv} {cenv : CicCompileEnv} {lenv : LcnfEnv}
    {curTok nextId : Nat} {curMem : GuestMem}
    (hsim : SimEnv Γ liveTok env cenv lenv curTok curMem nextId) :
    SimEnv Γ none env cenv lenv curTok curMem nextId :=
  ⟨hsim.1, hsim.2.1, hsim.2.2.1, fun _ h => by cases h⟩

private theorem simEnv_setPure {Γ : CicCtx} {liveTok : Option Nat}
    {env : CicEnv} {cenv : CicCompileEnv} {lenv : LcnfEnv}
    {curTok nextId x : Nat} {curMem : GuestMem}
    {s : CicSort} {v : CicVal} {lv : LoweredVal}
    (hsim : SimEnv Γ liveTok env cenv lenv curTok curMem nextId)
    (hb : LoweredValBound nextId s lv)
    (hrel : ValRel lenv curTok s v lv)
    (hnoShadow : liveTok ≠ some x) :
    SimEnv (Γ.set x s) liveTok (env.set x v) (cenv.set x lv) lenv curTok curMem nextId := by
  obtain ⟨h1, h2, h3, h4⟩ := hsim
  refine ⟨h1, h2, fun y sy hy hp => ?_, fun tok htok => ?_⟩
  · by_cases hxy : y = x
    · subst hxy
      simp only [CicCtx.set_self, Option.some.injEq] at hy
      subst hy
      exact ⟨v, lv, by simp, by simp, hb, hrel⟩
    · rw [CicCtx.set_ne _ _ _ _ hxy] at hy
      rw [CicEnv.set_ne _ _ _ _ hxy, CicCompileEnv.set_ne _ _ _ _ hxy]
      exact h3 y sy hy hp
  · have hne : tok ≠ x := fun heq => hnoShadow (heq ▸ htok)
    rw [CicEnv.set_ne _ _ _ _ hne]
    exact h4 tok htok

private theorem simEnv_setMem {Γ : CicCtx} {liveTok : Option Nat}
    {env : CicEnv} {cenv : CicCompileEnv}
    {lenv1 lenv2 : LcnfEnv} {t1 t2 nid1 nid2 x : Nat} {m1 m2 : GuestMem}
    (hsim : SimEnv Γ liveTok env cenv lenv1 t1 m1 nid1)
    (hle : nid1 ≤ nid2)
    (hag : ∀ id < nid1, lenv2 id = lenv1 id)
    (ht2 : t2 < nid2)
    (hmem2 : lenv2 t2 = some (.memTok m2))
    (hnotInΓ : Γ x = none) :
    SimEnv Γ (some x) (env.set x (.mem m2)) cenv lenv2 t2 m2 nid2 := by
  obtain ⟨_, _, h3, _⟩ := hsim
  refine ⟨ht2, hmem2, fun y sy hy hp => ?_, fun tok htok => ?_⟩
  · have hne : y ≠ x := fun heq => by subst heq; rw [hnotInΓ] at hy; cases hy
    rw [CicEnv.set_ne _ _ _ _ hne]
    obtain ⟨v, lv, hex, hcx, hb, hrel⟩ := h3 y sy hy hp
    exact ⟨v, lv, hex, hcx, loweredValBound_mono hle hb, valRel_pure_frame hag hp hb hrel⟩
  · injection htok with htok; subst htok; simp

private theorem simEnv_none_rebindMem {Γ : CicCtx} {liveTok : Option Nat}
    {env : CicEnv} {cenv : CicCompileEnv}
    {lenv1 lenv2 : LcnfEnv} {t1 t2 nid1 nid2 : Nat} {m1 m2 : GuestMem}
    (hsim : SimEnv Γ liveTok env cenv lenv1 t1 m1 nid1)
    (hle : nid1 ≤ nid2)
    (hag : ∀ id < nid1, lenv2 id = lenv1 id)
    (ht2 : t2 < nid2)
    (hmem2 : lenv2 t2 = some (.memTok m2)) :
    SimEnv Γ none env cenv lenv2 t2 m2 nid2 := by
  obtain ⟨_, _, h3, _⟩ := hsim
  refine ⟨ht2, hmem2, fun y sy hy hp => ?_, fun _ h => by cases h⟩
  obtain ⟨v, lv, hex, hcx, hb, hrel⟩ := h3 y sy hy hp
  exact ⟨v, lv, hex, hcx, loweredValBound_mono hle hb, valRel_pure_frame hag hp hb hrel⟩

private theorem bindJpParams_allocJpParams {s : CicSort} {nextId : Nat}
    {curEnv declEnv : LcnfEnv} {tokOut : Nat} {mOut : GuestMem}
    {v : CicVal} {lv : LoweredVal}
    (hmem : curEnv tokOut = some (.memTok mOut))
    (hrel : ValRel curEnv tokOut s v lv) :
    let (params, jpVal, jpTok, nid2) := allocJpParams s nextId
    ∃ env',
      bindJpParams curEnv declEnv params (packJpArgs s lv tokOut) = some env' ∧
      (∀ id < nextId, env' id = declEnv id) ∧
      jpTok < nid2 ∧
      env' jpTok = some (.memTok mOut) ∧
      LoweredValBound nid2 s jpVal ∧
      ValRel env' jpTok s v jpVal := by
  cases s with
  | prop =>
    cases v <;> simp only [ValRel] at hrel
    simp only [allocJpParams, packJpArgs, bindJpParams, evalArgMem, evalArg, hmem]
    refine ⟨(declEnv.set nextId ((evalArg curEnv .erased).getD .erased)).set (nextId + 1) (.memTok mOut),
      rfl, ?_, by omega, by simp, trivial, trivial⟩
    intro id hid
    rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega)]
  | data dty =>
    cases dty with
    | u64 =>
      cases v <;> cases lv <;> simp only [CicTy.resultSort, ValRel] at hrel <;> try exact False.elim hrel
      rename_i u a
      simp only [allocJpParams, packJpArgs, LoweredVal.asScalar, bindJpParams, hrel,
        evalArgMem, evalArg, hmem]
      refine ⟨(declEnv.set nextId (.u64 u)).set (nextId + 1) (.memTok mOut),
        rfl, ?_, by omega, by simp, ?_, ?_⟩
      · intro id hid
        rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega)]
      · intro id hid; injection hid with hid; omega
      · simp [ValRel, evalArgU64, evalArg, LcnfEnv.set_ne _ _ _ _ (show nextId ≠ nextId + 1 by omega)]
    | bool =>
      cases v <;> cases lv <;> simp only [CicTy.resultSort, ValRel] at hrel <;> try exact False.elim hrel
      rename_i b a
      simp only [allocJpParams, packJpArgs, LoweredVal.asScalar, bindJpParams, hrel,
        evalArgMem, evalArg, hmem]
      refine ⟨(declEnv.set nextId (.u64 (if b then 1 else 0))).set (nextId + 1) (.memTok mOut),
        rfl, ?_, by omega, by simp, ?_, ?_⟩
      · intro id hid
        rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega)]
      · intro id hid; injection hid with hid; omega
      · simp [ValRel, evalArgU64, evalArg, LcnfEnv.set_ne _ _ _ _ (show nextId ≠ nextId + 1 by omega)]
    | mem =>
      cases v <;> simp only [ValRel] at hrel
      rename_i m'
      have hmEq : m' = mOut := by
        rw [hmem, Option.some.injEq, LcnfVal.memTok.injEq] at hrel; exact hrel.symm
      subst hmEq
      simp only [allocJpParams, packJpArgs, bindJpParams, evalArgMem, evalArg, hmem]
      refine ⟨declEnv.set nextId (.memTok m'), rfl, ?_, by omega, by simp, trivial, by simp [ValRel]⟩
      intro id hid
      rw [LcnfEnv.set_ne _ _ _ _ (by omega)]
    | pairU64 =>
      cases v <;> cases lv <;> simp only [CicTy.resultSort, ValRel] at hrel <;> try exact False.elim hrel
      rename_i va vb la lb
      simp only [allocJpParams, packJpArgs, LoweredVal.asPair, bindJpParams, hrel.1, hrel.2,
        evalArgMem, evalArg, hmem]
      refine ⟨((declEnv.set nextId (.u64 va)).set (nextId + 1) (.u64 vb)).set (nextId + 2) (.memTok mOut),
        rfl, ?_, by omega, by simp, ?_, ?_⟩
      · intro id hid
        rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega),
            LcnfEnv.set_ne _ _ _ _ (by omega)]
      · exact ⟨fun id hid => by injection hid with hid; omega,
               fun id hid => by injection hid with hid; omega⟩
      · simp [ValRel, evalArgU64, evalArg,
          LcnfEnv.set_ne _ _ _ _ (show nextId ≠ nextId + 2 by omega),
          LcnfEnv.set_ne _ _ _ _ (show nextId ≠ nextId + 1 by omega),
          LcnfEnv.set_ne _ _ _ _ (show nextId + 1 ≠ nextId + 2 by omega)]
    | sumU64 =>
      cases v <;> cases lv <;> simp only [CicTy.resultSort, ValRel] at hrel <;> try exact False.elim hrel
      rename_i isR u lt lp
      simp only [allocJpParams, packJpArgs, LoweredVal.asSum, bindJpParams, hrel.1, hrel.2,
        evalArgMem, evalArg, hmem]
      refine ⟨((declEnv.set nextId (.u64 (if isR then 1 else 0))).set (nextId + 1) (.u64 u)).set (nextId + 2) (.memTok mOut),
        rfl, ?_, by omega, by simp, ?_, ?_⟩
      · intro id hid
        rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega),
            LcnfEnv.set_ne _ _ _ _ (by omega)]
      · exact ⟨fun id hid => by injection hid with hid; omega,
               fun id hid => by injection hid with hid; omega⟩
      · simp [ValRel, evalArgU64, evalArg,
          LcnfEnv.set_ne _ _ _ _ (show nextId ≠ nextId + 2 by omega),
          LcnfEnv.set_ne _ _ _ _ (show nextId ≠ nextId + 1 by omega),
          LcnfEnv.set_ne _ _ _ _ (show nextId + 1 ≠ nextId + 2 by omega)]
    | stateU64 =>
      cases v <;> cases lv <;> simp only [CicTy.resultSort, ValRel] at hrel <;> try exact False.elim hrel
      rename_i u m' la
      have hmEq : m' = mOut := by
        rw [hmem, Option.some.injEq, LcnfVal.memTok.injEq] at hrel
        exact hrel.2.symm
      subst hmEq
      simp only [allocJpParams, packJpArgs, LoweredVal.asStateVal, bindJpParams, hrel.1,
        evalArgMem, evalArg, hmem]
      refine ⟨(declEnv.set nextId (.u64 u)).set (nextId + 1) (.memTok m'),
        rfl, ?_, by omega, by simp, ?_, ?_⟩
      · intro id hid
        rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega)]
      · intro id hid; injection hid with hid; omega
      · simp [ValRel, evalArgU64, evalArg,
          LcnfEnv.set_ne _ _ _ _ (show nextId ≠ nextId + 1 by omega)]

/-- Helper: every well-typed pure `Sort 0` (`Prop`) term produces a `.proof _` value
    whenever `evalCic` terminates on it. -/
private def PureSortOk : CicSort → CicVal → Prop
  | .prop, .proof _ => True
  | .data .u64, .u64 _ => True
  | .data .bool, .bool _ => True
  | .data .pairU64, .pair _ _ => True
  | .data .sumU64, .sum _ _ => True
  | _, _ => False

private def PureValOk : CicTy → CicVal → Prop
  | .base s, v => PureSortOk s v
  | .pi dom cod, .clos cenv x _ body =>
      ∀ a, PureSortOk dom a →
        ∀ f r, evalCic f (CicEnv.set cenv x a) body = r →
          r ≠ .outOfFuel → ∃ v, r = .ok v ∧ PureValOk cod v
  | _, _ => False

private theorem pureValOk_of_valRel {lenv : LcnfEnv} {curTok : Nat}
    {s : CicSort} (hp : s.isPure = true) {v : CicVal} {lv : LoweredVal}
    (h : ValRel lenv curTok s v lv) : PureSortOk s v := by
  cases s with
  | prop => cases v <;> simp only [ValRel] at h <;> trivial
  | data dty =>
    cases dty <;> simp [CicSort.isPure, CicDataTy.isPure] at hp
    all_goals cases v <;> cases lv <;> simp only [ValRel] at h <;> trivial

private theorem evalCicWithArgs_nil {fuel : Nat} {env : CicEnv} {e : CicExpr} {r : CicOutcome}
    (h : evalCic fuel env e = r) : evalCicWithArgs fuel env e [] = r := by
  unfold evalCicWithArgs; rw [h]; cases r <;> cases fuel <;> rfl

private theorem evalCicWithArgs_abort {fuel : Nat} {env : CicEnv} {e : CicExpr}
    {err : UInt64} {m : GuestMem} (args : List CicVal)
    (h : evalCic fuel env e = .abort err m) :
    evalCicWithArgs fuel env e args = .abort err m := by
  simp [evalCicWithArgs, h]

private theorem evalCicWithArgs_trap {fuel : Nat} {env : CicEnv} {e : CicExpr}
    {code : ExitCode} (args : List CicVal)
    (h : evalCic fuel env e = .trap code) :
    evalCicWithArgs fuel env e args = .trap code := by
  simp [evalCicWithArgs, h]

/-- Named termination predicate avoiding dependent-match discriminant capture. -/
def CicOutcome.isTerminating : CicOutcome → Prop
  | .ok _ | .abort _ _ | .trap _ => True
  | _ => False

private theorem evalCicWithArgs_clos_step {f : Nat} {env cenv0 : CicEnv}
    {fn body0 : CicExpr} {x0 : Nat} {dom0 : CicSort} {vArg : CicVal}
    {args : List CicVal} {res : CicOutcome}
    (hfn : evalCic f env fn = .ok (.clos cenv0 x0 dom0 body0))
    (hres : res.isTerminating)
    (heval : (match evalCic f (CicEnv.set cenv0 x0 vArg) body0 with
      | .ok v => applyCicArgs (f + 1) v args
      | other => other) = res) :
    evalCicWithArgs (f + 2) env fn (vArg :: args) = res := by
  unfold evalCicWithArgs
  rw [evalCic_fuel_mono hfn (by intro h; cases h) (by omega)]
  simp only [applyCicArgs]
  cases hb : evalCic f (CicEnv.set cenv0 x0 vArg) body0 with
  | outOfFuel => simp [hb] at heval; subst heval; exact False.elim hres
  | ok vb =>
    simp only [hb] at heval
    rw [evalCic_fuel_mono hb (by intro h; cases h) (Nat.le_succ f)]
    exact heval
  | abort _ _ | trap _ | typeError =>
    simp only [hb] at heval
    rw [evalCic_fuel_mono hb (by intro h; cases h) (Nat.le_succ f)]
    exact heval

private theorem evalCic_pure_value_gen {Γ : CicCtx} {liveTok : Option Nat} {allowTrap : Bool}
    {e : CicExpr} {ty : CicTy} (hty : CicHasType Γ liveTok allowTrap e ty) :
    liveTok = none → allowTrap = false →
    ∀ {env : CicEnv} {f : Nat} {r : CicOutcome},
      (∀ x s, Γ x = some s → s.isPure = true → ∃ v, env x = some v ∧ PureSortOk s v) →
      evalCic f env e = r →
      r ≠ .outOfFuel →
      ∃ v, r = .ok v ∧ PureValOk ty v := by
  induction hty with
  | varPure hΓ hp =>
    intro _ _ env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      obtain ⟨v, hex, hok⟩ := henv _ _ hΓ hp
      simp only [evalCic, hex] at hev; subst hev; exact ⟨v, rfl, hok⟩
  | varMem | memLoad | memStore | mkState | abortWith | assertGuard
  | lamMem | appMem | letMem | letState =>
    intro hl ha; try cases hl; try cases ha
  | litU64 =>
    intro _ _ env f r _ hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' => simp only [evalCic] at hev; subst hev; exact ⟨.u64 _, rfl, trivial⟩
  | litBool =>
    intro _ _ env f r _ hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' => simp only [evalCic] at hev; subst hev; exact ⟨.bool _, rfl, trivial⟩
  | proofWitness =>
    intro _ _ env f r _ hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' => simp only [evalCic] at hev; subst hev; exact ⟨.proof _, rfl, trivial⟩
  | @primOp _ _ _ op l r' htot hl hr ihl ihr =>
    intro _ ha env f r henv hev hne
    have ht : primOpIsTotal op = true := by rcases htot with h | h; cases (ha.symm.trans h); exact h
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env l with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihl rfl ha henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihl rfl ha henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        rename_i u1
        simp only [h1] at hev
        cases h2 : evalCic f' env r' with
        | outOfFuel => simp [h2] at hev; exact absurd hev.symm hne
        | abort _ _ | trap _ | typeError =>
          obtain ⟨_, hc, _⟩ := ihr rfl ha henv h2 (by intro h; cases h); cases hc
        | ok v2 =>
          obtain ⟨_, hv2, hok2⟩ := ihr rfl ha henv h2 (by intro h; cases h)
          injection hv2 with hv2; subst hv2
          cases v2 <;> simp only [PureValOk, PureSortOk] at hok2 <;> try exact False.elim hok2
          rename_i u2
          obtain ⟨res, hres⟩ := evalPrimOp_total_isSome ht u1 u2
          simp only [h2, hres] at hev; subst hev
          exact ⟨.u64 res, rfl, trivial⟩
  | @cmpOp _ _ _ cmp l r' hl hr ihl ihr =>
    intro _ ha env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env l with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihl rfl ha henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihl rfl ha henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        simp only [h1] at hev
        cases h2 : evalCic f' env r' with
        | outOfFuel => simp [h2] at hev; exact absurd hev.symm hne
        | abort _ _ | trap _ | typeError =>
          obtain ⟨_, hc, _⟩ := ihr rfl ha henv h2 (by intro h; cases h); cases hc
        | ok v2 =>
          obtain ⟨_, hv2, hok2⟩ := ihr rfl ha henv h2 (by intro h; cases h)
          injection hv2 with hv2; subst hv2
          cases v2 <;> simp only [PureValOk, PureSortOk] at hok2 <;> try exact False.elim hok2
          simp only [h2] at hev; subst hev
          exact ⟨.bool _, rfl, trivial⟩
  | @mkPair _ _ _ a b ha hb iha ihb =>
    intro _ htr env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env a with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := iha rfl htr henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := iha rfl htr henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        simp only [h1] at hev
        cases h2 : evalCic f' env b with
        | outOfFuel => simp [h2] at hev; exact absurd hev.symm hne
        | abort _ _ | trap _ | typeError =>
          obtain ⟨_, hc, _⟩ := ihb rfl htr henv h2 (by intro h; cases h); cases hc
        | ok v2 =>
          obtain ⟨_, hv2, hok2⟩ := ihb rfl htr henv h2 (by intro h; cases h)
          injection hv2 with hv2; subst hv2
          cases v2 <;> simp only [PureValOk, PureSortOk] at hok2 <;> try exact False.elim hok2
          simp only [h2] at hev; subst hev
          exact ⟨.pair _ _, rfl, trivial⟩
  | @fst _ _ _ p hp ihp =>
    intro _ ha env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env p with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihp rfl ha henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihp rfl ha henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        simp only [h1] at hev; subst hev; exact ⟨.u64 _, rfl, trivial⟩
  | @snd _ _ _ p hp ihp =>
    intro _ ha env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env p with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihp rfl ha henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihp rfl ha henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        simp only [h1] at hev; subst hev; exact ⟨.u64 _, rfl, trivial⟩
  | @inl _ _ _ v hv ihv =>
    intro _ ha env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env v with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihv rfl ha henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihv rfl ha henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        simp only [h1] at hev; subst hev; exact ⟨.sum false _, rfl, trivial⟩
  | @inr _ _ _ v hv ihv =>
    intro _ ha env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env v with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihv rfl ha henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihv rfl ha henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        simp only [h1] at hev; subst hev; exact ⟨.sum true _, rfl, trivial⟩
  | @lamPure _ _ _ x dom body cod hp _ _ ihb =>
    intro hl ha env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev; subst hev
      refine ⟨.clos env x dom body, rfl, fun a ha' f2 r2 hev2 hne2 => ihb hl ha ?_ hev2 hne2⟩
      intro y sy hy hpy
      by_cases hxy : y = x
      · subst hxy; simp only [CicCtx.set_self, Option.some.injEq] at hy; subst hy
        exact ⟨a, by simp, ha'⟩
      · rw [CicCtx.set_ne _ _ _ _ hxy] at hy; rw [CicEnv.set_ne _ _ _ _ hxy]
        exact henv y sy hy hpy
  | @appProp _ _ _ fn arg cod ha hf iha ihf =>
    intro hl htr env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env arg with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := iha rfl rfl henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := iha rfl rfl henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        simp only [h1] at hev
        cases h2 : evalCic f' env fn with
        | outOfFuel => simp [h2] at hev; exact absurd hev.symm hne
        | abort _ _ | trap _ | typeError =>
          obtain ⟨_, hc, _⟩ := ihf hl htr henv h2 (by intro h; cases h); cases hc
        | ok v2 =>
          obtain ⟨_, hv2, hok2⟩ := ihf hl htr henv h2 (by intro h; cases h)
          injection hv2 with hv2; subst hv2
          cases v2 <;> simp only [PureValOk, PureSortOk] at hok2 <;> try exact False.elim hok2
          simp only [h2] at hev
          exact hok2 v1 hok1 f' r hev hne
  | @appPureData _ _ _ dty fn arg cod _ ha hf iha ihf =>
    intro hl htr env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env arg with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := iha rfl htr henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := iha rfl htr henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        simp only [h1] at hev
        cases h2 : evalCic f' env fn with
        | outOfFuel => simp [h2] at hev; exact absurd hev.symm hne
        | abort _ _ | trap _ | typeError =>
          obtain ⟨_, hc, _⟩ := ihf hl htr henv h2 (by intro h; cases h); cases hc
        | ok v2 =>
          obtain ⟨_, hv2, hok2⟩ := ihf hl htr henv h2 (by intro h; cases h)
          injection hv2 with hv2; subst hv2
          cases v2 <;> simp only [PureValOk, PureSortOk] at hok2 <;> try exact False.elim hok2
          simp only [h2] at hev
          exact hok2 v1 hok1 f' r hev hne
  | @letProp _ _ _ x rhs body _ _ hr _ ihr ihb =>
    intro hl htr env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env rhs with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihr rfl rfl henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihr rfl rfl henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        simp only [h1] at hev
        exact ihb hl htr (fun y sy hy hpy => by
          by_cases hxy : y = x
          · subst hxy; simp only [CicCtx.set_self, Option.some.injEq] at hy; subst hy
            exact ⟨v1, by simp, hok1⟩
          · rw [CicCtx.set_ne _ _ _ _ hxy] at hy; rw [CicEnv.set_ne _ _ _ _ hxy]
            exact henv y sy hy hpy) hev hne
  | @letPureData _ _ _ x dty rhs body _ _ _ hr _ ihr ihb =>
    intro hl htr env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env rhs with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihr rfl htr henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihr rfl htr henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        simp only [h1] at hev
        exact ihb hl htr (fun y sy hy hpy => by
          by_cases hxy : y = x
          · subst hxy; simp only [CicCtx.set_self, Option.some.injEq] at hy; subst hy
            exact ⟨v1, by simp, hok1⟩
          · rw [CicCtx.set_ne _ _ _ _ hxy] at hy; rw [CicEnv.set_ne _ _ _ _ hxy]
            exact henv y sy hy hpy) hev hne
  | @ite _ _ _ _ cond t fB _ _ hc ht hf ihc iht ihf =>
    intro hl htr env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env cond with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihc rfl htr henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihc rfl htr henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        rename_i b
        simp only [h1] at hev
        cases b with
        | true => simp only [↓reduceIte] at hev; exact iht hl htr henv hev hne
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hev; exact ihf hl htr henv hev hne
  | @casesSum _ _ _ _ scrut xL bodyL xR bodyR _ _ _ _ hs hl hr ihs ihl ihr =>
    intro hlt htr env f r henv hev hne
    cases f with
    | zero => simp [evalCic] at hev; exact absurd hev.symm hne
    | succ f' =>
      simp only [evalCic] at hev
      cases h1 : evalCic f' env scrut with
      | outOfFuel => simp [h1] at hev; exact absurd hev.symm hne
      | abort _ _ | trap _ | typeError =>
        obtain ⟨_, hc, _⟩ := ihs rfl htr henv h1 (by intro h; cases h); cases hc
      | ok v1 =>
        obtain ⟨_, hv1, hok1⟩ := ihs rfl htr henv h1 (by intro h; cases h)
        injection hv1 with hv1; subst hv1
        cases v1 <;> simp only [PureValOk, PureSortOk] at hok1 <;> try exact False.elim hok1
        rename_i isR u
        simp only [h1] at hev
        cases isR with
        | false =>
          exact ihl hlt htr (fun y sy hy hpy => by
            by_cases hxy : y = xL
            · subst hxy; simp only [CicCtx.set_self, Option.some.injEq] at hy; subst hy
              exact ⟨.u64 u, by simp, trivial⟩
            · rw [CicCtx.set_ne _ _ _ _ hxy] at hy; rw [CicEnv.set_ne _ _ _ _ hxy]
              exact henv y sy hy hpy) hev hne
        | true =>
          exact ihr hlt htr (fun y sy hy hpy => by
            by_cases hxy : y = xR
            · subst hxy; simp only [CicCtx.set_self, Option.some.injEq] at hy; subst hy
              exact ⟨.u64 u, by simp, trivial⟩
            · rw [CicCtx.set_ne _ _ _ _ hxy] at hy; rw [CicEnv.set_ne _ _ _ _ hxy]
              exact henv y sy hy hpy) hev hne

private theorem evalCic_pure_value {Γ : CicCtx} {e : CicExpr} {ty : CicTy}
    (hty : CicHasType Γ none false e ty)
    {env : CicEnv} {f : Nat} {r : CicOutcome}
    (henv : ∀ x s, Γ x = some s → s.isPure = true → ∃ v, env x = some v ∧ PureSortOk s v)
    (hev : evalCic f env e = r) (hne : r ≠ .outOfFuel) :
    ∃ v, r = .ok v ∧ PureValOk ty v :=
  evalCic_pure_value_gen hty rfl rfl henv hev hne

/-- Helper: extract a pure environment assumption from `SimEnv`. -/
private theorem pureEnv_of_simEnv {Γ : CicCtx} {liveTok : Option Nat}
    {env : CicEnv} {cenv : CicCompileEnv} {lenv : LcnfEnv}
    {curTok nextId : Nat} {curMem : GuestMem}
    (hsim : SimEnv Γ liveTok env cenv lenv curTok curMem nextId) :
    ∀ x s, Γ x = some s → s.isPure = true → ∃ v, env x = some v ∧ PureSortOk s v := by
  intro x s hx hp
  obtain ⟨v, lv, hex, _, _, hrel⟩ := hsim.2.2.1 x s hx hp
  exact ⟨v, hex, pureValOk_of_valRel hp hrel⟩

/-- **Core CPS Simulation Theorem (`lowerCont_sound`):**
    For ALL well-typed `CicExpr` `e`, ANY `fuelCic` where `evalCicWithArgs fuelCic env e args = res`
    (terminating cleanly with `.ok`, early `.abort`, or hardware `.trap`), and ANY continuation
    `cont` producing `finalRes`: `evalLcnf` on `lowerCont .soundPropOnly e ... cont` evaluates
    to the EXACT same `finalRes`! -/
theorem lowerCont_sound :
    ∀ (e : CicExpr) {Γ : CicCtx} {liveTok : Option Nat} {allowTrap : Bool} {ty : CicTy},
      CicHasType Γ liveTok allowTrap e ty →
      ∀ {fuelCic : Nat} {env : CicEnv} {cenv : CicCompileEnv} {lenv : LcnfEnv}
        {jps : LcnfJpEnv} {curTok nextId nextJp : Nat} {curMem : GuestMem}
        {args : List CicVal} {argStack : List LoweredVal}
        {res : CicOutcome} {finalRes : LcnfOutcome}
        {cont : LoweredVal → Nat → Nat → Nat → LcnfCode},
        SimEnv Γ liveTok env cenv lenv curTok curMem nextId →
        ArgStackRel lenv curTok nextId ty args argStack →
        evalCicWithArgs fuelCic env e args = res →
        res.isTerminating →
        (∀ v, res = .ok v →
          ∀ lenv' tokOut nid' njp' mOut lv,
            nextId ≤ nid' →
            (∀ id < nextId, lenv' id = lenv id) →
            tokOut < nid' →
            lenv' tokOut = some (.memTok mOut) →
            LoweredValBound nid' ty.resultSort lv →
            ValRel lenv' tokOut ty.resultSort v lv →
            (liveTok = none → ty.noMemArg = true → mOut = curMem) →
            ∃ fL, evalLcnf fL lenv' jps (cont lv tokOut nid' njp') = finalRes) →
        (∀ err m, res = .abort err m → finalRes = .abort err m) →
        (∀ code, res = .trap code → finalRes = .trap code) →
        ∃ fL, evalLcnf fL lenv jps
          (lowerCont .soundPropOnly e cenv curTok argStack nextId nextJp cont) = finalRes := by
  intro e
  induction e with
  | var id =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok _ _
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | varPure hΓ hp =>
        cases hstk
        obtain ⟨v, lv, hex, hcx, hb, hrel⟩ := hsim.2.2.1 id _ hΓ hp
        simp only [evalCicWithArgs, evalCic, hex, applyCicArgs] at heval
        subst heval
        simp only [lowerCont, hcx, Option.getD_some]
        exact hok v rfl lenv curTok nextId nextJp curMem lv (Nat.le_refl _)
          (fun _ _ => rfl) hsim.1 hsim.2.1 hb hrel (fun _ _ => rfl)
      | varMem =>
        cases hstk
        have hex := hsim.2.2.2 id rfl
        simp only [evalCicWithArgs, evalCic, hex, applyCicArgs] at heval
        subst heval
        simp only [lowerCont]
        exact hok (.mem curMem) rfl lenv curTok nextId nextJp curMem ((cenv id).getD .memTok)
          (Nat.le_refl _) (fun _ _ => rfl) hsim.1 hsim.2.1 trivial hsim.2.1 (fun h _ => by cases h)
  | litU64 v =>
    intro _ _ _ _ hty fuelCic _ _ lenv _ curTok nextId nextJp curMem _ _ _ _ _ hsim hstk heval hres hok _ _
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty; cases hstk
      simp only [evalCicWithArgs, evalCic, applyCicArgs] at heval
      subst heval
      exact hok (.u64 v) rfl lenv curTok nextId nextJp curMem (.scalar (.litU64 v))
        (Nat.le_refl _) (fun _ _ => rfl) hsim.1 hsim.2.1 (fun _ h => by cases h) rfl (fun _ _ => rfl)
  | litBool b =>
    intro _ _ _ _ hty fuelCic _ _ lenv _ curTok nextId nextJp curMem _ _ _ _ _ hsim hstk heval hres hok _ _
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty; cases hstk
      simp only [evalCicWithArgs, evalCic, applyCicArgs] at heval
      subst heval
      exact hok (.bool b) rfl lenv curTok nextId nextJp curMem (.scalar (.litU64 (if b then 1 else 0)))
        (Nat.le_refl _) (fun _ _ => rfl) hsim.1 hsim.2.1 (fun _ h => by cases h) rfl (fun _ _ => rfl)
  | proofWitness tag deps =>
    intro _ _ _ _ hty fuelCic _ _ lenv jps curTok nextId nextJp curMem _ _ _ _ cont hsim hstk heval hres hok _ _
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty; cases hstk
      simp only [evalCicWithArgs, evalCic, applyCicArgs] at heval
      subst heval
      have hne : curTok ≠ nextId := by have := hsim.1; omega
      obtain ⟨fL, hfL⟩ := hok (.proof _) rfl (lenv.set nextId .erased) curTok (nextId + 1) nextJp
        curMem .erased (by omega)
        (fun id hid => LcnfEnv.set_ne _ _ _ _ (by omega))
        (by have := hsim.1; omega)
        (by rw [LcnfEnv.set_ne _ _ _ _ hne]; exact hsim.2.1)
        trivial trivial (fun _ _ => rfl)
      exact ⟨fL + 1, by simpa [lowerCont, evalLcnf] using hfL⟩
  | primOp op lhs rhs ihl ihr =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | primOp _ hl hr =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env lhs with
        | outOfFuel | typeError =>
          simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vL =>
          cases vL with
          | u64 lv =>
            simp only [h1] at heval
            refine ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vL' hvL' lenv1 tok1 nid1 njp1 m1 lvL hle1 hag1 htok1 hmem1 hbL hrelL hm1eq
            injection hvL' with hvL'; subst hvL'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvL <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelL hbL <;> try exact False.elim hrelL
            rename_i aL
            have hsim1 := simEnv_frame (simEnv_dropTok hsim) hle1 hag1 htok1 hmem1
            cases h2 : evalCic f env rhs with
            | outOfFuel | typeError =>
              simp [h2] at heval; subst heval; exact False.elim hres
            | abort err m =>
              simp only [h2] at heval; subst heval
              exact ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | trap code =>
              simp only [h2] at heval; subst heval
              exact ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | ok vR =>
              cases vR with
              | u64 rv =>
                simp only [h2] at heval
                refine ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial ?_
                  (fun _ _ h => by cases h) (fun _ h => by cases h)
                intro vR' hvR' lenv2 tok2 nid2 njp2 m2 lvR hle2 hag2 htok2 hmem2 hbR hrelR hm2eq
                injection hvR' with hvR'; subst hvR'
                have hm2 : m2 = curMem := hm2eq rfl rfl; subst m2
                cases lvR <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelR hbR <;> try exact False.elim hrelR
                rename_i aR
                have hrelL2 : evalArgU64 lenv2 aL = some lv := by
                  rw [evalArgU64_eq_of_agree hag2 hbL]; exact hrelL
                cases hop : evalPrimOp op lv rv with
                | none =>
                  simp only [hop] at heval; subst heval
                  rw [htr .divByZeroOrOverflow rfl]
                  exact ⟨1, by simp [evalLcnf, LoweredVal.asScalar, hrelL2, hrelR, hop]⟩
                | some resU =>
                  simp only [hop, applyCicArgs] at heval; subst heval
                  obtain ⟨fL, hfL⟩ := hok (.u64 resU) rfl (lenv2.set nid2 (.u64 resU)) tok2 (nid2 + 1)
                    njp2 curMem (.scalar (.var nid2))
                    (by omega)
                    (fun id hid => by
                      rw [LcnfEnv.set_ne _ _ _ _ (by omega), hag2 id (by omega), hag1 id hid])
                    (by omega)
                    (by rw [LcnfEnv.set_ne _ _ _ _ (by omega)]; exact hmem2)
                    (fun id hid => by injection hid with hid; omega)
                    (by simp [CicTy.resultSort, ValRel, evalArgU64, evalArg])
                    (fun _ _ => rfl)
                  exact ⟨fL + 1, by simp only [evalLcnf, LoweredVal.asScalar, hrelL2, hrelR, hop]; exact hfL⟩
              | _ => simp [h2] at heval; subst heval; exact False.elim hres
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | cmpOp cmp lhs rhs ihl ihr =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | cmpOp hl hr =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env lhs with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vL =>
          cases vL with
          | u64 lv =>
            simp only [h1] at heval
            refine ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vL' hvL' lenv1 tok1 nid1 njp1 m1 lvL hle1 hag1 htok1 hmem1 hbL hrelL hm1eq
            injection hvL' with hvL'; subst hvL'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvL <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelL hbL <;> try exact False.elim hrelL
            rename_i aL
            have hsim1 := simEnv_frame (simEnv_dropTok hsim) hle1 hag1 htok1 hmem1
            cases h2 : evalCic f env rhs with
            | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
            | abort err m =>
              simp only [h2] at heval; subst heval
              exact ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | trap code =>
              simp only [h2] at heval; subst heval
              exact ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | ok vR =>
              cases vR with
              | u64 rv =>
                simp only [h2, applyCicArgs] at heval; subst heval
                refine ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial ?_
                  (fun _ _ h => by cases h) (fun _ h => by cases h)
                intro vR' hvR' lenv2 tok2 nid2 njp2 m2 lvR hle2 hag2 htok2 hmem2 hbR hrelR hm2eq
                injection hvR' with hvR'; subst hvR'
                have hm2 : m2 = curMem := hm2eq rfl rfl; subst m2
                cases lvR <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelR hbR <;> try exact False.elim hrelR
                rename_i aR
                have hrelL2 : evalArgU64 lenv2 aL = some lv := by
                  rw [evalArgU64_eq_of_agree hag2 hbL]; exact hrelL
                have hcmp := evalPrimOp_cmpOp cmp lv rv
                obtain ⟨fL, hfL⟩ := hok (.bool (evalJcc64 cmp.toJmpCond lv rv)) rfl
                  (lenv2.set nid2 (.u64 (if evalJcc64 cmp.toJmpCond lv rv then 1 else 0)))
                  tok2 (nid2 + 1) njp2 curMem (.scalar (.var nid2))
                  (by omega)
                  (fun id hid => by
                    rw [LcnfEnv.set_ne _ _ _ _ (by omega), hag2 id (by omega), hag1 id hid])
                  (by omega)
                  (by rw [LcnfEnv.set_ne _ _ _ _ (by omega)]; exact hmem2)
                  (fun id hid => by injection hid with hid; omega)
                  (by simp [CicTy.resultSort, ValRel, evalArgU64, evalArg])
                  (fun _ _ => rfl)
                exact ⟨fL + 1, by simp only [evalLcnf, LoweredVal.asScalar, hrelL2, hrelR, hcmp]; exact hfL⟩
              | _ => simp [h2] at heval; subst heval; exact False.elim hres
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | mkPair a b iha ihb =>
    intro _ _ _ _ hty fuelCic env _ lenv _ curTok nextId nextJp curMem _ _ _ _ _ hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | mkPair ha hb =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env a with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vA =>
          cases vA with
          | u64 va =>
            simp only [h1] at heval
            refine iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vA' hvA' lenv1 tok1 nid1 njp1 m1 lvA hle1 hag1 htok1 hmem1 hbA hrelA hm1eq
            injection hvA' with hvA'; subst hvA'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvA <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelA hbA <;> try exact False.elim hrelA
            rename_i aA
            have hsim1 := simEnv_frame (simEnv_dropTok hsim) hle1 hag1 htok1 hmem1
            cases h2 : evalCic f env b with
            | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
            | abort err m =>
              simp only [h2] at heval; subst heval
              exact ihb hb hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | trap code =>
              simp only [h2] at heval; subst heval
              exact ihb hb hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | ok vB =>
              cases vB with
              | u64 vb =>
                simp only [h2, applyCicArgs] at heval; subst heval
                refine ihb hb hsim1 .base (evalCicWithArgs_nil h2) trivial ?_
                  (fun _ _ h => by cases h) (fun _ h => by cases h)
                intro vB' hvB' lenv2 tok2 nid2 njp2 m2 lvB hle2 hag2 htok2 hmem2 hbB hrelB hm2eq
                injection hvB' with hvB'; subst hvB'
                have hm2 : m2 = curMem := hm2eq rfl rfl; subst m2
                cases lvB <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelB hbB <;> try exact False.elim hrelB
                rename_i aB
                exact hok (.pair va vb) rfl lenv2 tok2 nid2 njp2 curMem (.pair aA aB)
                  (Nat.le_trans hle1 hle2)
                  (fun id hid => (hag2 id (by omega)).trans (hag1 id hid))
                  htok2 hmem2
                  ⟨fun id hid => Nat.lt_of_lt_of_le (hbA id hid) hle2, hbB⟩
                  ⟨by rw [evalArgU64_eq_of_agree hag2 hbA]; exact hrelA, hrelB⟩
                  (fun _ _ => rfl)
              | _ => simp [h2] at heval; subst heval; exact False.elim hres
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | fst p ihp =>
    intro _ _ _ _ hty fuelCic env _ lenv _ _ _ _ curMem _ _ _ _ _ hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | fst hp =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env p with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihp hp (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihp hp (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vP =>
          cases vP with
          | pair va vb =>
            simp only [h1, applyCicArgs] at heval; subst heval
            refine ihp hp (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vP' hvP' lenv1 tok1 nid1 njp1 m1 lvP hle1 hag1 htok1 hmem1 hbP hrelP hm1eq
            injection hvP' with hvP'; subst hvP'
            cases lvP <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelP hbP <;> try exact False.elim hrelP
            exact hok (.u64 va) rfl lenv1 tok1 nid1 njp1 m1 (.scalar _)
              hle1 hag1 htok1 hmem1 hbP.1 hrelP.1 (fun _ _ => hm1eq rfl rfl)
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | snd p ihp =>
    intro _ _ _ _ hty fuelCic env _ lenv _ _ _ _ curMem _ _ _ _ _ hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | snd hp =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env p with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihp hp (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihp hp (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vP =>
          cases vP with
          | pair va vb =>
            simp only [h1, applyCicArgs] at heval; subst heval
            refine ihp hp (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vP' hvP' lenv1 tok1 nid1 njp1 m1 lvP hle1 hag1 htok1 hmem1 hbP hrelP hm1eq
            injection hvP' with hvP'; subst hvP'
            cases lvP <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelP hbP <;> try exact False.elim hrelP
            exact hok (.u64 vb) rfl lenv1 tok1 nid1 njp1 m1 (.scalar _)
              hle1 hag1 htok1 hmem1 hbP.2 hrelP.2 (fun _ _ => hm1eq rfl rfl)
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | inl v ihv =>
    intro _ _ _ _ hty fuelCic env _ lenv _ _ _ _ curMem _ _ _ _ _ hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | inl hv =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env v with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vV =>
          cases vV with
          | u64 u =>
            simp only [h1, applyCicArgs] at heval; subst heval
            refine ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vV' hvV' lenv1 tok1 nid1 njp1 m1 lvV hle1 hag1 htok1 hmem1 hbV hrelV hm1eq
            injection hvV' with hvV'; subst hvV'
            cases lvV <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelV hbV <;> try exact False.elim hrelV
            exact hok (.sum false u) rfl lenv1 tok1 nid1 njp1 m1 (.sum (.litU64 0) _)
              hle1 hag1 htok1 hmem1 ⟨(fun _ h => by cases h), hbV⟩ ⟨rfl, hrelV⟩ (fun _ _ => hm1eq rfl rfl)
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | inr v ihv =>
    intro _ _ _ _ hty fuelCic env _ lenv _ _ _ _ curMem _ _ _ _ _ hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | inr hv =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env v with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vV =>
          cases vV with
          | u64 u =>
            simp only [h1, applyCicArgs] at heval; subst heval
            refine ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vV' hvV' lenv1 tok1 nid1 njp1 m1 lvV hle1 hag1 htok1 hmem1 hbV hrelV hm1eq
            injection hvV' with hvV'; subst hvV'
            cases lvV <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelV hbV <;> try exact False.elim hrelV
            exact hok (.sum true u) rfl lenv1 tok1 nid1 njp1 m1 (.sum (.litU64 1) _)
              hle1 hag1 htok1 hmem1 ⟨(fun _ h => by cases h), hbV⟩ ⟨rfl, hrelV⟩ (fun _ _ => hm1eq rfl rfl)
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | memLoad w addr off tokExpr iha iht =>
    intro _ liveTok _ _ hty fuelCic env _ lenv jps curTok nextId nextJp curMem _ _ _ _ cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | memLoad ha ht =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env addr with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vA =>
          cases vA with
          | u64 baseAddr =>
            simp only [h1] at heval
            refine iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vA' hvA' lenv1 tok1 nid1 njp1 m1 lvA hle1 hag1 htok1 hmem1 hbA hrelA hm1eq
            injection hvA' with hvA'; subst hvA'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvA <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelA hbA <;> try exact False.elim hrelA
            rename_i aAddr
            have hsim1 := simEnv_frame hsim hle1 hag1 htok1 hmem1
            cases h2 : evalCic f env tokExpr with
            | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
            | abort err m =>
              simp only [h2] at heval; subst heval
              exact iht ht hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | trap code =>
              simp only [h2] at heval; subst heval
              exact iht ht hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | ok vT =>
              cases vT with
              | mem m =>
                simp only [h2] at heval
                refine iht ht hsim1 .base (evalCicWithArgs_nil h2) trivial ?_
                  (fun _ _ h => by cases h) (fun _ h => by cases h)
                intro vT' hvT' lenv2 tok2 nid2 njp2 m2 _ hle2 hag2 htok2 hmem2 _ hrelT _
                injection hvT' with hvT'; subst hvT'
                simp only [CicTy.resultSort, ValRel] at hrelT
                have hrelA2 : evalArgU64 lenv2 aAddr = some baseAddr := by
                  rw [evalArgU64_eq_of_agree hag2 hbA]; exact hrelA
                cases hld : m.load w (effMemAddr baseAddr off) with
                | none =>
                  simp only [hld] at heval; subst heval
                  rw [htr .accessViolation rfl]
                  exact ⟨1, by simp [evalLcnf, LoweredVal.asScalar, hrelA2, evalArgMem, evalArg, hrelT, hld]⟩
                | some v =>
                  simp only [hld, applyCicArgs] at heval; subst heval
                  let env' := (lenv2.set nid2 (.u64 v)).set (nid2 + 1) (.memTok m)
                  obtain ⟨fL, hfL⟩ := hok (.state v m) rfl env' (nid2 + 1) (nid2 + 2) njp2 m
                    (.state (.var nid2)) (by omega)
                    (fun id hid => by
                      simp only [env']
                      rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega),
                          hag2 id (by omega), hag1 id hid])
                    (by omega) (by simp [env'])
                    (fun id hid => by injection hid with hid; omega)
                    ⟨by simp [env', evalArgU64, evalArg,
                          LcnfEnv.set_ne _ _ _ _ (show nid2 ≠ nid2 + 1 by omega)],
                     by simp [env']⟩
                    (fun hnone _ => False.elim (by
                      have h := cicHasType_none_pure (hnone ▸ ht) rfl
                      simp [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] at h))
                  exact ⟨fL + 1, by
                    simp only [evalLcnf, LoweredVal.asScalar, hrelA2, evalArgMem, evalArg, hrelT, hld,
                      bne_self_eq_false, Bool.or_self, ↓reduceIte]
                    exact hfL⟩
              | _ => simp [h2] at heval; subst heval; exact False.elim hres
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | memStore w addr off val tokExpr iha ihv iht =>
    intro _ liveTok _ _ hty fuelCic env _ lenv jps curTok nextId nextJp curMem _ _ _ _ cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | memStore ha hv ht =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env addr with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vA =>
          cases vA with
          | u64 baseAddr =>
            simp only [h1] at heval
            refine iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vA' hvA' lenv1 tok1 nid1 njp1 m1 lvA hle1 hag1 htok1 hmem1 hbA hrelA hm1eq
            injection hvA' with hvA'; subst hvA'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvA <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelA hbA <;> try exact False.elim hrelA
            rename_i aAddr
            have hsim1 := simEnv_frame (simEnv_dropTok hsim) hle1 hag1 htok1 hmem1
            cases h2 : evalCic f env val with
            | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
            | abort err m =>
              simp only [h2] at heval; subst heval
              exact ihv hv hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | trap code =>
              simp only [h2] at heval; subst heval
              exact ihv hv hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | ok vV =>
              cases vV with
              | u64 uVal =>
                simp only [h2] at heval
                refine ihv hv hsim1 .base (evalCicWithArgs_nil h2) trivial ?_
                  (fun _ _ h => by cases h) (fun _ h => by cases h)
                intro vV' hvV' lenv2 tok2 nid2 njp2 m2 lvV hle2 hag2 htok2 hmem2 hbV hrelV hm2eq
                injection hvV' with hvV'; subst hvV'
                have hm2 : m2 = curMem := hm2eq rfl rfl; subst m2
                cases lvV <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelV hbV <;> try exact False.elim hrelV
                rename_i aVal
                have hsim2 := simEnv_frame hsim (Nat.le_trans hle1 hle2)
                  (fun id hid => (hag2 id (by omega)).trans (hag1 id hid)) htok2 hmem2
                cases h3 : evalCic f env tokExpr with
                | outOfFuel | typeError => simp [h3] at heval; subst heval; exact False.elim hres
                | abort err m =>
                  simp only [h3] at heval; subst heval
                  exact iht ht hsim2 .base (evalCicWithArgs_nil h3) trivial
                    (fun _ h => by cases h) hab htr
                | trap code =>
                  simp only [h3] at heval; subst heval
                  exact iht ht hsim2 .base (evalCicWithArgs_nil h3) trivial
                    (fun _ h => by cases h) hab htr
                | ok vT =>
                  cases vT with
                  | mem m =>
                    simp only [h3] at heval
                    refine iht ht hsim2 .base (evalCicWithArgs_nil h3) trivial ?_
                      (fun _ _ h => by cases h) (fun _ h => by cases h)
                    intro vT' hvT' lenv3 tok3 nid3 njp3 m3 _ hle3 hag3 htok3 hmem3 _ hrelT _
                    injection hvT' with hvT'; subst hvT'
                    simp only [CicTy.resultSort, ValRel] at hrelT
                    have hrelA3 : evalArgU64 lenv3 aAddr = some baseAddr := by
                      rw [evalArgU64_eq_of_agree hag3 (fun id hid => Nat.lt_of_lt_of_le (hbA id hid) hle2),
                          evalArgU64_eq_of_agree hag2 hbA]; exact hrelA
                    have hrelV3 : evalArgU64 lenv3 aVal = some uVal := by
                      rw [evalArgU64_eq_of_agree hag3 hbV]; exact hrelV
                    cases hst : m.store w (effMemAddr baseAddr off) uVal with
                    | none =>
                      simp only [hst] at heval; subst heval
                      rw [htr .accessViolation rfl]
                      exact ⟨1, by simp [evalLcnf, LoweredVal.asScalar, hrelA3, hrelV3, evalArgMem, evalArg, hrelT, hst]⟩
                    | some m' =>
                      simp only [hst, applyCicArgs] at heval; subst heval
                      obtain ⟨fL, hfL⟩ := hok (.mem m') rfl (lenv3.set nid3 (.memTok m')) nid3 (nid3 + 1)
                        njp3 m' .memTok (by omega)
                        (fun id hid => by
                          rw [LcnfEnv.set_ne _ _ _ _ (by omega), hag3 id (by omega),
                              hag2 id (by omega), hag1 id hid])
                        (by omega) (by simp) trivial (by simp [CicTy.resultSort, ValRel])
                        (fun hnone _ => False.elim (by
                          have h := cicHasType_none_pure (hnone ▸ ht) rfl
                          simp [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] at h))
                      exact ⟨fL + 1, by
                        simp only [evalLcnf, LoweredVal.asScalar, hrelA3, hrelV3, evalArgMem, evalArg,
                          hrelT, hst, bne_self_eq_false, ↓reduceIte]
                        exact hfL⟩
                  | _ => simp [h3] at heval; subst heval; exact False.elim hres
              | _ => simp [h2] at heval; subst heval; exact False.elim hres
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | mkState val tokExpr ihv iht =>
    intro _ liveTok _ _ hty fuelCic env _ lenv _ _ _ _ curMem _ _ _ _ _ hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | mkState hv ht =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env val with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vV =>
          cases vV with
          | u64 u =>
            simp only [h1] at heval
            refine ihv hv (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vV' hvV' lenv1 tok1 nid1 njp1 m1 lvV hle1 hag1 htok1 hmem1 hbV hrelV hm1eq
            injection hvV' with hvV'; subst hvV'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvV <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelV hbV <;> try exact False.elim hrelV
            rename_i aVal
            have hsim1 := simEnv_frame hsim hle1 hag1 htok1 hmem1
            cases h2 : evalCic f env tokExpr with
            | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
            | abort err m =>
              simp only [h2] at heval; subst heval
              exact iht ht hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | trap code =>
              simp only [h2] at heval; subst heval
              exact iht ht hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | ok vT =>
              cases vT with
              | mem m =>
                simp only [h2, applyCicArgs] at heval; subst heval
                refine iht ht hsim1 .base (evalCicWithArgs_nil h2) trivial ?_
                  (fun _ _ h => by cases h) (fun _ h => by cases h)
                intro vT' hvT' lenv2 tok2 nid2 njp2 m2 _ hle2 hag2 htok2 hmem2 _ hrelT _
                injection hvT' with hvT'; subst hvT'
                simp only [CicTy.resultSort, ValRel] at hrelT
                exact hok (.state u m) rfl lenv2 tok2 nid2 njp2 m (.state aVal)
                  (Nat.le_trans hle1 hle2)
                  (fun id hid => (hag2 id (by omega)).trans (hag1 id hid))
                  htok2 hrelT
                  (fun id hid => Nat.lt_of_lt_of_le (hbV id hid) hle2)
                  ⟨by rw [evalArgU64_eq_of_agree hag2 hbV]; exact hrelV, hrelT⟩
                  (fun hnone _ => False.elim (by
                    have h := cicHasType_none_pure (hnone ▸ ht) rfl
                    simp [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] at h))
              | _ => simp [h2] at heval; subst heval; exact False.elim hres
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | abortWith errCode tokExpr iht =>
    intro _ _ _ _ hty fuelCic env _ _ _ _ _ _ _ _ _ _ _ _ hsim hstk heval hres _ hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | abortWith ht =>
        cases hstk
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env tokExpr with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact iht ht hsim .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact iht ht hsim .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vT =>
          cases vT with
          | mem m =>
            simp only [h1] at heval; subst heval
            refine iht ht hsim .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vT' hvT' lenv1 tok1 _ _ _ _ _ _ _ _ _ hrelT _
            injection hvT' with hvT'; subst hvT'
            simp only [CicTy.resultSort, ValRel] at hrelT
            rw [hab errCode m rfl]
            exact ⟨1, by simp [evalLcnf, evalArgMem, evalArg, hrelT]⟩
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | assertGuard cmp lhs rhs errCode tokExpr tokOutId body ihl ihr iht ihb =>
    intro Γ liveTok _ ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | assertGuard hnotΓ hl hr ht hb =>
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env lhs with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vL =>
          cases vL with
          | u64 lv =>
            simp only [h1] at heval
            refine ihl hl (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vL' hvL' lenv1 tok1 nid1 njp1 m1 lvL hle1 hag1 htok1 hmem1 hbL hrelL hm1eq
            injection hvL' with hvL'; subst hvL'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvL <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelL hbL <;> try exact False.elim hrelL
            rename_i aL
            have hsim1 := simEnv_frame (simEnv_dropTok hsim) hle1 hag1 htok1 hmem1
            cases h2 : evalCic f env rhs with
            | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
            | abort err m =>
              simp only [h2] at heval; subst heval
              exact ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | trap code =>
              simp only [h2] at heval; subst heval
              exact ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial
                (fun _ h => by cases h) hab htr
            | ok vR =>
              cases vR with
              | u64 rv =>
                simp only [h2] at heval
                refine ihr hr hsim1 .base (evalCicWithArgs_nil h2) trivial ?_
                  (fun _ _ h => by cases h) (fun _ h => by cases h)
                intro vR' hvR' lenv2 tok2 nid2 njp2 m2 lvR hle2 hag2 htok2 hmem2 hbR hrelR hm2eq
                injection hvR' with hvR'; subst hvR'
                have hm2 : m2 = curMem := hm2eq rfl rfl; subst m2
                cases lvR <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelR hbR <;> try exact False.elim hrelR
                rename_i aR
                have hsim2 := simEnv_frame hsim (Nat.le_trans hle1 hle2)
                  (fun id hid => (hag2 id (by omega)).trans (hag1 id hid)) htok2 hmem2
                cases h3 : evalCic f env tokExpr with
                | outOfFuel | typeError => simp [h3] at heval; subst heval; exact False.elim hres
                | abort err m =>
                  simp only [h3] at heval; subst heval
                  exact iht ht hsim2 .base (evalCicWithArgs_nil h3) trivial
                    (fun _ h => by cases h) hab htr
                | trap code =>
                  simp only [h3] at heval; subst heval
                  exact iht ht hsim2 .base (evalCicWithArgs_nil h3) trivial
                    (fun _ h => by cases h) hab htr
                | ok vT =>
                  cases vT with
                  | mem m =>
                    simp only [h3] at heval
                    refine iht ht hsim2 .base (evalCicWithArgs_nil h3) trivial ?_
                      (fun _ _ h => by cases h) (fun _ h => by cases h)
                    intro vT' hvT' lenv3 tok3 nid3 njp3 m3 _ hle3 hag3 htok3 hmem3 _ hrelT _
                    injection hvT' with hvT'; subst hvT'
                    simp only [CicTy.resultSort, ValRel] at hrelT
                    have hrelL3 : evalArgU64 lenv3 aL = some lv := by
                      rw [evalArgU64_eq_of_agree hag3 (fun id hid => Nat.lt_of_lt_of_le (hbL id hid) hle2),
                          evalArgU64_eq_of_agree hag2 hbL]; exact hrelL
                    have hrelR3 : evalArgU64 lenv3 aR = some rv := by
                      rw [evalArgU64_eq_of_agree hag3 hbR]; exact hrelR
                    cases hc : evalJcc64 cmp.toJmpCond lv rv with
                    | false =>
                      simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval; subst heval
                      rw [hab errCode m rfl]
                      exact ⟨1, by simp [evalLcnf, LoweredVal.asScalar, hrelL3, hrelR3, evalArgMem, evalArg, hrelT, hc]⟩
                    | true =>
                      simp only [hc, ↓reduceIte] at heval
                      have hbodyEv : evalCicWithArgs (f + 1) (env.set tokOutId (.mem m)) body args = res := by
                        unfold evalCicWithArgs
                        cases hbd : evalCic f (env.set tokOutId (.mem m)) body with
                        | outOfFuel => simp [hbd] at heval; subst heval; exact False.elim hres
                        | ok vb =>
                          simp only [hbd] at heval
                          rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
                          exact heval
                        | abort _ _ | trap _ | typeError =>
                          simp only [hbd] at heval
                          rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
                          exact heval
                      have hle123 : nextId ≤ nid3 := Nat.le_trans (Nat.le_trans hle1 hle2) hle3
                      have hag123 : ∀ id < nextId, lenv3 id = lenv id := fun id hid =>
                        (hag3 id (by omega)).trans ((hag2 id (by omega)).trans (hag1 id hid))
                      have hsim3 := simEnv_setMem hsim hle123 hag123 htok3 hrelT hnotΓ
                      have hstk3 : ArgStackRel lenv3 tok3 nid3 ty args argStack :=
                        argStackRel_pure_frame hle123 hag123 (cicHasType_some_noMemArg hb) hstk
                      obtain ⟨fL, hfL⟩ := ihb hb hsim3 hstk3 hbodyEv hres
                        (fun v hv lenv4 tok4 nid4 njp4 m4 lv4 hle4 hag4 htok4 hmem4 hb4 hrel4 _ =>
                          hok v hv lenv4 tok4 nid4 njp4 m4 lv4 (Nat.le_trans hle123 hle4)
                            (fun id hid => (hag4 id (by omega)).trans (hag123 id hid))
                            htok4 hmem4 hb4 hrel4 (fun hnone _ => False.elim (by
                              have h := cicHasType_none_pure (hnone ▸ ht) rfl
                              simp [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] at h)))
                        hab htr
                      exact ⟨fL + 1, by
                        simp only [evalLcnf, LoweredVal.asScalar, hrelL3, hrelR3, evalArgMem, evalArg, hrelT, hc, ↓reduceIte]
                        exact hfL⟩
                  | _ => simp [h3] at heval; subst heval; exact False.elim hres
              | _ => simp [h2] at heval; subst heval; exact False.elim hres
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | lam x dom body ihb =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | lamPure hp hns hb =>
        cases hstk with
        | @pi _ _ vA lvA _ _ hba hva hstk' =>
          simp only [evalCicWithArgs, evalCic, applyCicArgs] at heval
          have hbodyEv : evalCicWithArgs f (env.set x vA) body _ = res := heval
          cases dom with
          | prop =>
            have hne : curTok ≠ nextId := by have := hsim.1; omega
            have hle1 : nextId ≤ nextId + 1 := by omega
            have hag1 : ∀ id < nextId, (lenv.set nextId .erased) id = lenv id :=
              fun id hid => LcnfEnv.set_ne _ _ _ _ (by omega)
            have hmem1 : (lenv.set nextId .erased) curTok = some (.memTok curMem) := by
              rw [LcnfEnv.set_ne _ _ _ _ hne]; exact hsim.2.1
            have hsim1 := simEnv_setPure (x := x) (s := .prop) (v := vA) (lv := .erased)
              (simEnv_frame hsim hle1 hag1 (by have := hsim.1; omega) hmem1)
              trivial (by cases vA <;> simp only [ValRel] at hva ⊢ <;> first | exact False.elim hva | trivial) hns
            have hstk1 := argStackRel_frame hle1 hag1
              (fun m hm => by rw [LcnfEnv.set_ne _ _ _ _ hne]; exact hm) hstk'
            obtain ⟨fL, hfL⟩ := ihb hb hsim1 hstk1 hbodyEv hres
              (fun v hv lenv' tokOut nid' njp' mOut lv hle' hag' htok' hmem' hb' hrel' hmEq =>
                hok v hv lenv' tokOut nid' njp' mOut lv (Nat.le_trans hle1 hle')
                  (fun id hid => (hag' id (by omega)).trans (hag1 id hid))
                  htok' hmem' hb' hrel' (fun hnone hnm => hmEq hnone (by simpa [CicTy.noMemArg, CicSort.isPure] using hnm)))
              hab htr
            exact ⟨fL + 1, by simpa [lowerCont, evalLcnf] using hfL⟩
          | data dty =>
            cases dty <;> simp [CicSort.isPure, CicDataTy.isPure] at hp
            all_goals
              simp only [lowerCont]
              have hsim1 := simEnv_setPure hsim hba hva hns
              exact ihb hb hsim1 hstk' hbodyEv hres
                (fun v hv lenv' tokOut nid' njp' mOut lv hle' hag' htok' hmem' hb' hrel' hmEq =>
                  hok v hv lenv' tokOut nid' njp' mOut lv hle' hag' htok' hmem' hb' hrel'
                    (fun hnone hnm => hmEq hnone (by simpa [CicTy.noMemArg, CicSort.isPure, CicDataTy.isPure] using hnm)))
                hab htr
      | lamMem hnotΓ hb =>
        cases hstk with
        | pi hba hva hstk' =>
          rename_i vMem lvMem restArgs restStk
          cases vMem <;> simp only [ValRel] at hva <;> try exact False.elim hva
          rename_i mArg
          have hmEq : mArg = curMem := by
            rw [hsim.2.1, Option.some.injEq, LcnfVal.memTok.injEq] at hva; exact hva.symm
          subst hmEq
          simp only [evalCicWithArgs, evalCic, applyCicArgs] at heval
          simp only [lowerCont]
          have hsim1 := simEnv_setMem hsim (Nat.le_refl _) (fun _ _ => rfl) hsim.1 hsim.2.1 hnotΓ
          exact ihb hb hsim1 hstk' heval hres
            (fun v hv lenv' tokOut nid' njp' mOut lv hle' hag' htok' hmem' hb' hrel' _ =>
              hok v hv lenv' tokOut nid' njp' mOut lv hle' hag' htok' hmem' hb' hrel'
                (fun _ hnm => by simp [CicTy.noMemArg, CicSort.isPure, CicDataTy.isPure] at hnm))
            hab htr
  | app dom fn arg ihf iha =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | appProp ha hf =>
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env arg with
        | outOfFuel => simp [h1] at heval; subst heval; exact False.elim hres
        | abort _ _ | trap _ | typeError =>
          obtain ⟨_, hc, _⟩ := evalCic_pure_value ha (pureEnv_of_simEnv hsim) h1 (by intro h; cases h); cases hc
        | ok vArg =>
          obtain ⟨_, hvArg, hokArg⟩ := evalCic_pure_value ha (pureEnv_of_simEnv hsim) h1 (by intro h; cases h)
          injection hvArg with hvArg; subst hvArg
          cases vArg <;> simp only [PureValOk, PureSortOk] at hokArg <;> try exact False.elim hokArg
          rename_i pfVal
          simp only [h1] at heval
          cases h2 : evalCic f env fn with
          | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
          | abort err m =>
            simp only [h2] at heval; subst heval
            exact ihf hf hsim (.pi (v := .proof pfVal) trivial trivial hstk)
              (evalCicWithArgs_abort (.proof pfVal :: args) h2) trivial
              (fun _ h => by cases h) hab htr
          | trap code =>
            simp only [h2] at heval; subst heval
            exact ihf hf hsim (.pi (v := .proof pfVal) trivial trivial hstk)
              (evalCicWithArgs_trap (.proof pfVal :: args) h2) trivial
              (fun _ h => by cases h) hab htr
          | ok vf =>
            cases vf with
            | clos cenv0 x0 dom0 body0 =>
              simp only [h2] at heval
              have hfnEv := evalCicWithArgs_clos_step h2 hres heval
              simp only [lowerCont]
              exact ihf hf hsim (.pi (v := .proof pfVal) trivial trivial hstk) hfnEv hres
                (fun v hv lenv' tokOut nid' njp' mOut lv hle' hag' htok' hmem' hb' hrel' hmEq =>
                  hok v hv lenv' tokOut nid' njp' mOut lv hle' hag' htok' hmem' hb' hrel'
                    (fun hnone hnm => hmEq hnone (by simpa [CicTy.noMemArg, CicSort.isPure] using hnm)))
                hab htr
            | _ => simp [h2] at heval; subst heval; exact False.elim hres
      | appPureData hp ha hf =>
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env arg with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vArg =>
          simp only [h1] at heval
          refine iha ha (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
            (fun _ _ h => by cases h) (fun _ h => by cases h)
          intro vArg' hvArg' lenv1 tok1 nid1 njp1 m1 lvArg hle1 hag1 htok1 hmem1 hbArg hrelArg hm1eq
          injection hvArg' with hvArg'; subst hvArg'
          have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
          have hsim1 := simEnv_frame hsim hle1 hag1 htok1 hmem1
          have hstk1 := argStackRel_frame hle1 hag1
            (fun m hm => by rw [hsim.2.1, Option.some.injEq, LcnfVal.memTok.injEq] at hm; subst hm; exact hmem1) hstk
          cases h2 : evalCic f env fn with
          | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
          | abort err m =>
            simp only [h2] at heval; subst heval
            exact ihf hf hsim1 (.pi hbArg hrelArg hstk1) (evalCicWithArgs_abort (vArg :: args) h2) trivial
              (fun _ h => by cases h) hab htr
          | trap code =>
            simp only [h2] at heval; subst heval
            exact ihf hf hsim1 (.pi hbArg hrelArg hstk1) (evalCicWithArgs_trap (vArg :: args) h2) trivial
              (fun _ h => by cases h) hab htr
          | ok vf =>
            cases vf with
            | clos cenv0 x0 dom0 body0 =>
              simp only [h2] at heval
              have hfnEv := evalCicWithArgs_clos_step h2 hres heval
              exact ihf hf hsim1 (.pi hbArg hrelArg hstk1) hfnEv hres
                (fun v hv lenv2 tok2 nid2 njp2 m2 lv2 hle2 hag2 htok2 hmem2 hb2 hrel2 hm2eq =>
                  hok v hv lenv2 tok2 nid2 njp2 m2 lv2 (Nat.le_trans hle1 hle2)
                    (fun id hid => (hag2 id (by omega)).trans (hag1 id hid))
                    htok2 hmem2 hb2 hrel2
                    (fun hnone hnm => hm2eq hnone (by simpa [CicTy.noMemArg, CicSort.isPure, hp] using hnm)))
                hab htr
            | _ => simp [h2] at heval; subst heval; exact False.elim hres
      | appMem ha hf =>
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env arg with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact iha ha hsim .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact iha ha hsim .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vArg =>
          simp only [h1] at heval
          refine iha ha hsim .base (evalCicWithArgs_nil h1) trivial ?_
            (fun _ _ h => by cases h) (fun _ h => by cases h)
          intro vArg' hvArg' lenv1 tok1 nid1 njp1 m1 lvArg hle1 hag1 htok1 hmem1 hbArg hrelArg _
          injection hvArg' with hvArg'; subst hvArg'
          have hsim1 := simEnv_none_rebindMem hsim hle1 hag1 htok1 hmem1
          have hstk1 := argStackRel_pure_frame (t2 := tok1) hle1 hag1 (cicHasType_none_piMem_cod_noMemArg hf) hstk
          cases h2 : evalCic f env fn with
          | outOfFuel | typeError => simp [h2] at heval; subst heval; exact False.elim hres
          | abort err m =>
            simp only [h2] at heval; subst heval
            exact ihf hf hsim1 (.pi hbArg hrelArg hstk1) (evalCicWithArgs_abort (vArg :: args) h2) trivial
              (fun _ h => by cases h) hab htr
          | trap code =>
            simp only [h2] at heval; subst heval
            exact ihf hf hsim1 (.pi hbArg hrelArg hstk1) (evalCicWithArgs_trap (vArg :: args) h2) trivial
              (fun _ h => by cases h) hab htr
          | ok vf =>
            cases vf with
            | clos cenv0 x0 dom0 body0 =>
              simp only [h2] at heval
              have hfnEv := evalCicWithArgs_clos_step h2 hres heval
              exact ihf hf hsim1 (.pi hbArg hrelArg hstk1) hfnEv hres
                (fun v hv lenv2 tok2 nid2 njp2 m2 lv2 hle2 hag2 htok2 hmem2 hb2 hrel2 _ =>
                  hok v hv lenv2 tok2 nid2 njp2 m2 lv2 (Nat.le_trans hle1 hle2)
                    (fun id hid => (hag2 id (by omega)).trans (hag1 id hid))
                    htok2 hmem2 hb2 hrel2
                    (fun hnone _ => False.elim (by
                      have h := cicHasType_none_pure (hnone ▸ ha) rfl
                      simp [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] at h)))
                hab htr
            | _ => simp [h2] at heval; subst heval; exact False.elim hres
  | letE x dom rhs body ihr ihb =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | letProp hns hr hb =>
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env rhs with
        | outOfFuel => simp [h1] at heval; subst heval; exact False.elim hres
        | abort _ _ | trap _ | typeError =>
          obtain ⟨_, hc, _⟩ := evalCic_pure_value hr (pureEnv_of_simEnv hsim) h1 (by intro h; cases h); cases hc
        | ok vR =>
          obtain ⟨_, hvR, hokR⟩ := evalCic_pure_value hr (pureEnv_of_simEnv hsim) h1 (by intro h; cases h)
          injection hvR with hvR; subst hvR
          cases vR <;> simp only [PureValOk, PureSortOk] at hokR <;> try exact False.elim hokR
          rename_i pfVal
          simp only [h1] at heval
          have hbodyEv : evalCicWithArgs (f + 1) (env.set x (.proof pfVal)) body args = res := by
            unfold evalCicWithArgs
            cases hbd : evalCic f (env.set x (.proof pfVal)) body with
            | outOfFuel => simp [hbd] at heval; subst heval; exact False.elim hres
            | ok vb =>
              simp only [hbd] at heval
              rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
              exact heval
            | abort _ _ | trap _ | typeError =>
              simp only [hbd] at heval
              rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
              exact heval
          have hne : curTok ≠ nextId := by have := hsim.1; omega
          have hle1 : nextId ≤ nextId + 1 := by omega
          have hag1 : ∀ id < nextId, (lenv.set nextId .erased) id = lenv id :=
            fun id hid => LcnfEnv.set_ne _ _ _ _ (by omega)
          have hmem1 : (lenv.set nextId .erased) curTok = some (.memTok curMem) := by
            rw [LcnfEnv.set_ne _ _ _ _ hne]; exact hsim.2.1
          have hsim1 := simEnv_setPure (x := x) (s := .prop) (v := .proof pfVal) (lv := .erased)
            (simEnv_frame hsim hle1 hag1 (by have := hsim.1; omega) hmem1) trivial trivial hns
          have hstk1 := argStackRel_frame hle1 hag1
            (fun m hm => by rw [LcnfEnv.set_ne _ _ _ _ hne]; exact hm) hstk
          obtain ⟨fL, hfL⟩ := ihb hb hsim1 hstk1 hbodyEv hres
            (fun v hv lenv' tokOut nid' njp' mOut lv hle' hag' htok' hmem' hb' hrel' hmEq =>
              hok v hv lenv' tokOut nid' njp' mOut lv (Nat.le_trans hle1 hle')
                (fun id hid => (hag' id (by omega)).trans (hag1 id hid))
                htok' hmem' hb' hrel' hmEq)
            hab htr
          exact ⟨fL + 1, by simpa [lowerCont, evalLcnf] using hfL⟩
      | @letPureData _ _ _ _ dty _ _ _ hp hns hr hb =>
        cases dty <;> simp [CicDataTy.isPure] at hp
        all_goals
          simp only [evalCicWithArgs, evalCic] at heval
          cases h1 : evalCic f env rhs with
          | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
          | abort err m =>
            simp only [h1] at heval; subst heval
            exact ihr hr (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
              (fun _ h => by cases h) hab htr
          | trap code =>
            simp only [h1] at heval; subst heval
            exact ihr hr (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
              (fun _ h => by cases h) hab htr
          | ok vR =>
            simp only [h1] at heval
            simp only [lowerCont]
            refine ihr hr (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vR' hvR' lenv1 tok1 nid1 njp1 m1 lvR hle1 hag1 htok1 hmem1 hbR hrelR hm1eq
            injection hvR' with hvR'; subst hvR'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            have hsim1 := simEnv_setPure (simEnv_frame hsim hle1 hag1 htok1 hmem1) hbR hrelR hns
            have hstk1 := argStackRel_frame hle1 hag1
              (fun m hm => by rw [hsim.2.1, Option.some.injEq, LcnfVal.memTok.injEq] at hm; subst hm; exact hmem1) hstk
            have hbodyEv : evalCicWithArgs (f + 1) (env.set x vR) body args = res := by
              unfold evalCicWithArgs
              cases hbd : evalCic f (env.set x vR) body with
              | outOfFuel => simp [hbd] at heval; subst heval; exact False.elim hres
              | ok vb =>
                simp only [hbd] at heval
                rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
                exact heval
              | abort _ _ | trap _ | typeError =>
                simp only [hbd] at heval
                rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
                exact heval
            exact ihb hb hsim1 hstk1 hbodyEv hres
              (fun v hv lenv2 tok2 nid2 njp2 m2 lv2 hle2 hag2 htok2 hmem2 hb2 hrel2 hm2eq =>
                hok v hv lenv2 tok2 nid2 njp2 m2 lv2 (Nat.le_trans hle1 hle2)
                  (fun id hid => (hag2 id (by omega)).trans (hag1 id hid))
                  htok2 hmem2 hb2 hrel2 hm2eq)
              hab htr
      | letMem hnotΓ hr hb =>
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env rhs with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihr hr hsim .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihr hr hsim .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vR =>
          simp only [h1] at heval
          simp only [lowerCont]
          refine ihr hr hsim .base (evalCicWithArgs_nil h1) trivial ?_
            (fun _ _ h => by cases h) (fun _ h => by cases h)
          intro vR' hvR' lenv1 tok1 nid1 njp1 m1 _ hle1 hag1 htok1 hmem1 _ hrelR _
          injection hvR' with hvR'; subst hvR'
          cases vR with
          | mem mR =>
            simp only [CicTy.resultSort, ValRel] at hrelR
            have hsim1 := simEnv_setMem hsim hle1 hag1 htok1 hrelR hnotΓ
            have hstk1 := argStackRel_pure_frame (t2 := tok1) hle1 hag1 (cicHasType_some_noMemArg hb) hstk
            have hbodyEv : evalCicWithArgs (f + 1) (env.set x (.mem mR)) body args = res := by
              unfold evalCicWithArgs
              cases hbd : evalCic f (env.set x (.mem mR)) body with
              | outOfFuel => simp [hbd] at heval; subst heval; exact False.elim hres
              | ok vb =>
                simp only [hbd] at heval
                rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
                exact heval
              | abort _ _ | trap _ | typeError =>
                simp only [hbd] at heval
                rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
                exact heval
            exact ihb hb hsim1 hstk1 hbodyEv hres
              (fun v hv lenv2 tok2 nid2 njp2 m2 lv2 hle2 hag2 htok2 hmem2 hb2 hrel2 _ =>
                hok v hv lenv2 tok2 nid2 njp2 m2 lv2 (Nat.le_trans hle1 hle2)
                  (fun id hid => (hag2 id (by omega)).trans (hag1 id hid))
                  htok2 hmem2 hb2 hrel2
                  (fun hnone _ => False.elim (by
                    have h := cicHasType_none_pure (hnone ▸ hr) rfl
                    simp [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] at h)))
              hab htr
          | _ => simp [CicTy.resultSort, ValRel] at hrelR
  | letState xVal xTok rhs body ihr ihb =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | letState hneVT hnotΓ hr hb =>
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env rhs with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihr hr hsim .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihr hr hsim .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vR =>
          cases vR with
          | state v m =>
            simp only [h1] at heval
            simp only [lowerCont]
            refine ihr hr hsim .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vR' hvR' lenv1 tok1 nid1 njp1 m1 lvR hle1 hag1 htok1 hmem1 hbR hrelR _
            injection hvR' with hvR'; subst hvR'
            cases lvR <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelR hbR <;> try exact False.elim hrelR
            rename_i aVal
            have hsimM := simEnv_setMem hsim hle1 hag1 htok1 hrelR.2 hnotΓ
            have hsim1 : SimEnv (Γ.set xVal (.data .u64)) (some xTok)
                ((env.set xVal (.u64 v)).set xTok (.mem m))
                (cenv.set xVal (.scalar aVal)) lenv1 tok1 m nid1 := by
              have hsw : ∀ k,
                  ((env.set xVal (.u64 v)).set xTok (.mem m)) k =
                  ((env.set xTok (.mem m)).set xVal (.u64 v)) k := by
                intro k
                by_cases hk1 : k = xTok
                · subst hk1; simp [CicEnv.set_ne _ _ _ _ (Ne.symm hneVT)]
                · by_cases hk2 : k = xVal
                  · subst hk2; simp [CicEnv.set_ne _ _ _ _ hneVT]
                  · simp [CicEnv.set_ne _ _ _ _ hk1, CicEnv.set_ne _ _ _ _ hk2]
              exact simEnv_env_ext hsw
                (simEnv_setPure (s := .data .u64) (v := .u64 v) (lv := .scalar aVal)
                  hsimM hbR hrelR.1 (fun h => hneVT (Option.some.inj h).symm))
            have hstk1 := argStackRel_pure_frame (t2 := tok1) hle1 hag1 (cicHasType_some_noMemArg hb) hstk
            have hbodyEv : evalCicWithArgs (f + 1) ((env.set xVal (.u64 v)).set xTok (.mem m)) body args = res := by
              unfold evalCicWithArgs
              cases hbd : evalCic f ((env.set xVal (.u64 v)).set xTok (.mem m)) body with
              | outOfFuel => simp [hbd] at heval; subst heval; exact False.elim hres
              | ok vb =>
                simp only [hbd] at heval
                rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
                exact heval
              | abort _ _ | trap _ | typeError =>
                simp only [hbd] at heval
                rw [evalCic_fuel_mono hbd (by intro h; cases h) (Nat.le_succ f)]
                exact heval
            exact ihb hb hsim1 hstk1 hbodyEv hres
              (fun v' hv' lenv2 tok2 nid2 njp2 m2 lv2 hle2 hag2 htok2 hmem2 hb2 hrel2 _ =>
                hok v' hv' lenv2 tok2 nid2 njp2 m2 lv2 (Nat.le_trans hle1 hle2)
                  (fun id hid => (hag2 id (by omega)).trans (hag1 id hid))
                  htok2 hmem2 hb2 hrel2
                  (fun hnone _ => False.elim (by
                    have h := cicHasType_none_pure (hnone ▸ hr) rfl
                    simp [CicTy.resultSort, CicSort.isPure, CicDataTy.isPure] at h)))
              hab htr
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | ite resSort cond t fB ihc iht ihf =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | ite hresSort hc ht hf =>
        subst hresSort
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env cond with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihc hc (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihc hc (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vC =>
          cases vC with
          | bool b =>
            simp only [h1] at heval
            simp only [lowerCont]
            refine ihc hc (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vC' hvC' lenv1 tok1 nid1 njp1 m1 lvC hle1 hag1 htok1 hmem1 hbC hrelC hm1eq
            injection hvC' with hvC'; subst hvC'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvC <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelC hbC <;> try exact False.elim hrelC
            rename_i aCond
            rcases hall : allocJpParams ty.resultSort nid1 with ⟨jpParams, jpVal, jpTok, nid2⟩
            have hnid_le : nid1 ≤ nid2 := by
              cases hrt : ty.resultSort with
              | prop => simp [hrt, allocJpParams] at hall; rcases hall with ⟨_, _, _, rfl⟩; omega
              | data dty => cases dty <;> (simp [hrt, allocJpParams] at hall; rcases hall with ⟨_, _, _, rfl⟩; omega)
            let entry : LcnfJpEntry :=
              { jpId := njp1, params := jpParams, declEnv := lenv1,
                jpBody := cont jpVal jpTok nid2 (njp1 + 1), isLoop := false }
            have hsim1 := simEnv_frame hsim (Nat.le_trans hle1 hnid_le) hag1 (by omega) hmem1
            have hstk1 := argStackRel_frame (Nat.le_trans hle1 hnid_le) hag1
              (fun m hm => by rw [hsim.2.1, Option.some.injEq, LcnfVal.memTok.injEq] at hm; subst hm; exact hmem1) hstk
            cases b with
            | true =>
              simp only [↓reduceIte] at heval
              have htEv : evalCicWithArgs (f + 1) env t args = res := by
                unfold evalCicWithArgs
                cases hbt : evalCic f env t with
                | outOfFuel => simp [hbt] at heval; subst heval; exact False.elim hres
                | ok vt =>
                  simp only [hbt] at heval
                  rw [evalCic_fuel_mono hbt (by intro h; cases h) (Nat.le_succ f)]
                  exact heval
                | abort _ _ | trap _ | typeError =>
                  simp only [hbt] at heval
                  rw [evalCic_fuel_mono hbt (by intro h; cases h) (Nat.le_succ f)]
                  exact heval
              obtain ⟨fBranch, hfBranch⟩ := iht ht (jps := entry :: jps) (nextJp := njp1 + 1)
                (cont := fun v tok _ _ => .jmp njp1 (packJpArgs ty.resultSort v tok))
                hsim1 hstk1 htEv hres
                (fun v hv lenv2 tok2 _ _ m2 lv2 _ _ _ hmem2 _ hrel2 hm2eq => by
                  have hbp := bindJpParams_allocJpParams (nextId := nid1) (declEnv := lenv1) hmem2 hrel2
                  simp only [hall] at hbp
                  obtain ⟨envJp, hbind, hagJp, hjpTokLt, hjpMem, hjpB, hjpRel⟩ := hbp
                  obtain ⟨fCont, hfCont⟩ := hok v hv envJp jpTok nid2 (njp1 + 1) m2 jpVal
                    (Nat.le_trans hle1 hnid_le)
                    (fun id hid => (hagJp id (by omega)).trans (hag1 id hid))
                    hjpTokLt hjpMem hjpB hjpRel hm2eq
                  exact ⟨fCont + 1, by
                    simp only [evalLcnf, findJpWithTail, entry, beq_self_eq_true,
                      ↓reduceIte, hbind, Bool.false_eq_true]
                    exact hfCont⟩)
                hab htr
              refine ⟨fBranch + 2, ?_⟩
              simp only [hall, evalLcnf, LoweredVal.asScalar]
              rw [hrelC]
              simp only [evalArgU64, evalArg,
                show evalJcc64 .ne 1 0 = true by decide, ↓reduceIte]
              exact hfBranch
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at heval
              have hfEv : evalCicWithArgs (f + 1) env fB args = res := by
                unfold evalCicWithArgs
                cases hbf : evalCic f env fB with
                | outOfFuel => simp [hbf] at heval; subst heval; exact False.elim hres
                | ok vf =>
                  simp only [hbf] at heval
                  rw [evalCic_fuel_mono hbf (by intro h; cases h) (Nat.le_succ f)]
                  exact heval
                | abort _ _ | trap _ | typeError =>
                  simp only [hbf] at heval
                  rw [evalCic_fuel_mono hbf (by intro h; cases h) (Nat.le_succ f)]
                  exact heval
              obtain ⟨fBranch, hfBranch⟩ := ihf hf (jps := entry :: jps) (nextJp := njp1 + 1)
                (cont := fun v tok _ _ => .jmp njp1 (packJpArgs ty.resultSort v tok))
                hsim1 hstk1 hfEv hres
                (fun v hv lenv2 tok2 _ _ m2 lv2 _ _ _ hmem2 _ hrel2 hm2eq => by
                  have hbp := bindJpParams_allocJpParams (nextId := nid1) (declEnv := lenv1) hmem2 hrel2
                  simp only [hall] at hbp
                  obtain ⟨envJp, hbind, hagJp, hjpTokLt, hjpMem, hjpB, hjpRel⟩ := hbp
                  obtain ⟨fCont, hfCont⟩ := hok v hv envJp jpTok nid2 (njp1 + 1) m2 jpVal
                    (Nat.le_trans hle1 hnid_le)
                    (fun id hid => (hagJp id (by omega)).trans (hag1 id hid))
                    hjpTokLt hjpMem hjpB hjpRel hm2eq
                  exact ⟨fCont + 1, by
                    simp only [evalLcnf, findJpWithTail, entry, beq_self_eq_true,
                      ↓reduceIte, hbind, Bool.false_eq_true]
                    exact hfCont⟩)
                hab htr
              refine ⟨fBranch + 2, ?_⟩
              simp only [hall, evalLcnf, LoweredVal.asScalar]
              rw [hrelC]
              simp only [evalArgU64, evalArg,
                show evalJcc64 .ne 0 0 = false by decide, Bool.false_eq_true, ↓reduceIte]
              exact hfBranch
          | _ => simp [h1] at heval; subst heval; exact False.elim hres
  | casesSum resSort scrut xL bodyL xR bodyR ihs ihl ihr =>
    intro Γ liveTok allowTrap ty hty fuelCic env cenv lenv jps curTok nextId nextJp curMem
      args argStack res finalRes cont hsim hstk heval hres hok hab htr
    cases fuelCic with
    | zero => simp [evalCicWithArgs, evalCic] at heval; subst heval; exact False.elim hres
    | succ f =>
      cases hty with
      | casesSum hresSort hnsL hnsR hs hl hr =>
        subst hresSort
        simp only [evalCicWithArgs, evalCic] at heval
        cases h1 : evalCic f env scrut with
        | outOfFuel | typeError => simp [h1] at heval; subst heval; exact False.elim hres
        | abort err m =>
          simp only [h1] at heval; subst heval
          exact ihs hs (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | trap code =>
          simp only [h1] at heval; subst heval
          exact ihs hs (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial
            (fun _ h => by cases h) hab htr
        | ok vS =>
          cases vS with
          | sum isR payVal =>
            simp only [h1] at heval
            simp only [lowerCont]
            refine ihs hs (simEnv_dropTok hsim) .base (evalCicWithArgs_nil h1) trivial ?_
              (fun _ _ h => by cases h) (fun _ h => by cases h)
            intro vS' hvS' lenv1 tok1 nid1 njp1 m1 lvS hle1 hag1 htok1 hmem1 hbS hrelS hm1eq
            injection hvS' with hvS'; subst hvS'
            have hm1 : m1 = curMem := hm1eq rfl rfl; subst m1
            cases lvS <;> simp only [CicTy.resultSort, ValRel, LoweredValBound] at hrelS hbS <;> try exact False.elim hrelS
            rename_i aTag aPay
            rcases hall : allocJpParams ty.resultSort nid1 with ⟨jpParams, jpVal, jpTok, nid2⟩
            have hnid_le : nid1 ≤ nid2 := by
              cases hrt : ty.resultSort with
              | prop => simp [hrt, allocJpParams] at hall; rcases hall with ⟨_, _, _, rfl⟩; omega
              | data dty => cases dty <;> (simp [hrt, allocJpParams] at hall; rcases hall with ⟨_, _, _, rfl⟩; omega)
            let entry : LcnfJpEntry :=
              { jpId := njp1, params := jpParams, declEnv := lenv1,
                jpBody := cont jpVal jpTok nid2 (njp1 + 1), isLoop := false }
            have hsimBase := simEnv_frame hsim (Nat.le_trans hle1 hnid_le) hag1 (by omega) hmem1
            have hstk1 := argStackRel_frame (Nat.le_trans hle1 hnid_le) hag1
              (fun m hm => by rw [hsim.2.1, Option.some.injEq, LcnfVal.memTok.injEq] at hm; subst hm; exact hmem1) hstk
            have hbPay2 : LoweredValBound nid2 (.data .u64) (.scalar aPay) :=
              fun id hid => Nat.lt_of_lt_of_le (hbS.2 id hid) hnid_le
            cases isR with
            | false =>
              have hsimL := simEnv_setPure (s := .data .u64) (v := .u64 payVal) (lv := .scalar aPay)
                hsimBase hbPay2 hrelS.2 hnsL
              have hlEv : evalCicWithArgs (f + 1) (env.set xL (.u64 payVal)) bodyL args = res := by
                unfold evalCicWithArgs
                cases hbl : evalCic f (env.set xL (.u64 payVal)) bodyL with
                | outOfFuel => simp [hbl] at heval; subst heval; exact False.elim hres
                | ok vl =>
                  simp only [hbl] at heval
                  rw [evalCic_fuel_mono hbl (by intro h; cases h) (Nat.le_succ f)]
                  exact heval
                | abort _ _ | trap _ | typeError =>
                  simp only [hbl] at heval
                  rw [evalCic_fuel_mono hbl (by intro h; cases h) (Nat.le_succ f)]
                  exact heval
              obtain ⟨fBranch, hfBranch⟩ := ihl hl (jps := entry :: jps) (nextJp := njp1 + 1)
                (cont := fun v tok _ _ => .jmp njp1 (packJpArgs ty.resultSort v tok))
                hsimL hstk1 hlEv hres
                (fun v hv lenv2 tok2 _ _ m2 lv2 _ _ _ hmem2 _ hrel2 hm2eq => by
                  have hbp := bindJpParams_allocJpParams (nextId := nid1) (declEnv := lenv1) hmem2 hrel2
                  simp only [hall] at hbp
                  obtain ⟨envJp, hbind, hagJp, hjpTokLt, hjpMem, hjpB, hjpRel⟩ := hbp
                  obtain ⟨fCont, hfCont⟩ := hok v hv envJp jpTok nid2 (njp1 + 1) m2 jpVal
                    (Nat.le_trans hle1 hnid_le)
                    (fun id hid => (hagJp id (by omega)).trans (hag1 id hid))
                    hjpTokLt hjpMem hjpB hjpRel hm2eq
                  exact ⟨fCont + 1, by
                    simp only [evalLcnf, findJpWithTail, entry, beq_self_eq_true,
                      ↓reduceIte, hbind, Bool.false_eq_true]
                    exact hfCont⟩)
                hab htr
              refine ⟨fBranch + 2, ?_⟩
              simp only [hall, evalLcnf, LoweredVal.asSum, hrelS.1, Bool.false_eq_true, ↓reduceIte,
                List.find?, beq_self_eq_true]
              exact hfBranch
            | true =>
              have hsimR := simEnv_setPure (s := .data .u64) (v := .u64 payVal) (lv := .scalar aPay)
                hsimBase hbPay2 hrelS.2 hnsR
              have hrEv : evalCicWithArgs (f + 1) (env.set xR (.u64 payVal)) bodyR args = res := by
                unfold evalCicWithArgs
                cases hbr : evalCic f (env.set xR (.u64 payVal)) bodyR with
                | outOfFuel => simp [hbr] at heval; subst heval; exact False.elim hres
                | ok vr =>
                  simp only [hbr] at heval
                  rw [evalCic_fuel_mono hbr (by intro h; cases h) (Nat.le_succ f)]
                  exact heval
                | abort _ _ | trap _ | typeError =>
                  simp only [hbr] at heval
                  rw [evalCic_fuel_mono hbr (by intro h; cases h) (Nat.le_succ f)]
                  exact heval
              obtain ⟨fBranch, hfBranch⟩ := ihr hr (jps := entry :: jps) (nextJp := njp1 + 1)
                (cont := fun v tok _ _ => .jmp njp1 (packJpArgs ty.resultSort v tok))
                hsimR hstk1 hrEv hres
                (fun v hv lenv2 tok2 _ _ m2 lv2 _ _ _ hmem2 _ hrel2 hm2eq => by
                  have hbp := bindJpParams_allocJpParams (nextId := nid1) (declEnv := lenv1) hmem2 hrel2
                  simp only [hall] at hbp
                  obtain ⟨envJp, hbind, hagJp, hjpTokLt, hjpMem, hjpB, hjpRel⟩ := hbp
                  obtain ⟨fCont, hfCont⟩ := hok v hv envJp jpTok nid2 (njp1 + 1) m2 jpVal
                    (Nat.le_trans hle1 hnid_le)
                    (fun id hid => (hagJp id (by omega)).trans (hag1 id hid))
                    hjpTokLt hjpMem hjpB hjpRel hm2eq
                  exact ⟨fCont + 1, by
                    simp only [evalLcnf, findJpWithTail, entry, beq_self_eq_true,
                      ↓reduceIte, hbind, Bool.false_eq_true]
                    exact hfCont⟩)
                hab htr
              refine ⟨fBranch + 2, ?_⟩
              simp only [hall, evalLcnf, LoweredVal.asSum, hrelS.1, ↓reduceIte,
                List.find?, show ((0 : UInt64) == 1) = false by decide]
              exact hfBranch
          | _ => simp [h1] at heval; subst heval; exact False.elim hres

/-! ### 7. Landmark Universal Stage-0 Theorems (`#trjitt_verify_axioms`-Gated) -/

/-- **Landmark Theorem 1 (`lowerCicToLcnf_sound`):**
    For ALL well-typed state-returning `CicExpr` programs `e`, ALL well-typed CIC/LCNF
    environments `(env, cenv, lenv)` with initial `GuestMem` `curMem`, and ALL `fuelCic`
    where `evalCic fuelCic env e` produces a clean `(UInt64, GuestMem)` return (`.ok (.state v m)`),
    early abort (`.abort err m`), or trap (`.trap code`):
    there exists `fuelLcnf` such that for EVERY `fuel ≥ fuelLcnf`, `Trjitt.Lcnf.evalLcnf` on
    `lowerCicToLcnf cenv tokId nextId e` yields the **EXACT SAME `(UInt64, GuestMem)` outcome**
    — with every `Sort 0` (`Prop`) subterm completely erased! -/
theorem lowerCicToLcnf_sound
    (e : CicExpr) {Γ : CicCtx} {liveTok : Option Nat}
    (hty : CicHasType Γ liveTok true e (.base (.data .stateU64)))
    {fuelCic : Nat} {env : CicEnv} {cenv : CicCompileEnv} {lenv : LcnfEnv}
    {tokId nextId : Nat} {curMem : GuestMem} {res : CicOutcome}
    (hsim : SimEnv Γ liveTok env cenv lenv tokId curMem nextId)
    (heval : evalCic fuelCic env e = res)
    (hres : match res with
      | .ok (.state _ _) | .abort _ _ | .trap _ => True
      | _ => False) :
    ∃ fuelLcnf, ∀ fuel ≥ fuelLcnf,
      evalLcnf fuel lenv [] (lowerCicToLcnf cenv tokId nextId e) = cicOutcomeToLcnf res := by
  have hres' : res.isTerminating := by
    cases res <;> first | trivial | exact hres
  have hneLcnf : cicOutcomeToLcnf res ≠ .outOfFuel := by
    cases res with
    | ok v => cases v <;> simp [cicOutcomeToLcnf] at hres ⊢
    | abort _ _ | trap _ => simp [cicOutcomeToLcnf]
    | outOfFuel | typeError => exact False.elim hres
  have hevArgs : evalCicWithArgs fuelCic env e [] = res := evalCicWithArgs_nil heval
  obtain ⟨fL, hfL⟩ := lowerCont_sound e hty (jps := []) (finalRes := cicOutcomeToLcnf res)
    (cont := fun lv tokOut _ _ => .ret lv.asStateVal (.var tokOut))
    hsim .base hevArgs hres'
    (fun v hv lenv' tokOut _ _ _ lv _ _ _ _ _ hrel _ => by
      subst hv
      cases v <;> simp only at hres
      rename_i u m
      cases lv <;> simp only [CicTy.resultSort, ValRel] at hrel <;> try exact False.elim hrel
      rename_i aVal
      exact ⟨1, by
        simp [evalLcnf, LoweredVal.asStateVal, hrel.1, evalArgMem, evalArg, hrel.2, cicOutcomeToLcnf]⟩)
    (fun err m hab => by subst hab; rfl)
    (fun code htr => by subst htr; rfl)
  exact ⟨fL, fun fuel hge => evalLcnf_fuel_mono hfL hneLcnf hge⟩

#trjitt_verify_axioms Trjitt.Lcnf.CicSound.lowerCicToLcnf_sound

/-- **Unified Stage-0 + Stage-1 Erasure & Linear-Conservation Composition (`lowerCicToLcnf_erased_and_imp_sound`):**
    Composes `lowerCicToLcnf_sound`, `lowerCicToLcnf_checkLinearToken`,
    `Trjitt.Lcnf.lcnf_zero_erasure_sound`, and `Trjitt.Lcnf.checkLinearToken_sound`:
    for ALL well-typed `CicExpr` programs `e`, evaluating:
    1. Surface CIC `evalCic` (with live `Sort 0` `Prop` witnesses and closures),
    2. Lowered quantitative LCNF `evalLcnf (lowerCicToLcnf ...)`,
    3. Completely `.zero`-erased LCNF `evalLcnf (eraseZeroQtyCode [] (lowerCicToLcnf ...))`, AND
    4. Imperative single-threaded in-place `GuestMem` execution `evalLcnfImp`
    ALL produce the **exact same `(UInt64, GuestMem)` outcome**! -/
theorem lowerCicToLcnf_erased_and_imp_sound
    (e : CicExpr) {Γ : CicCtx} {liveTok : Option Nat}
    (hty : CicHasType Γ liveTok true e (.base (.data .stateU64)))
    {fuelCic : Nat} {env : CicEnv} {cenv : CicCompileEnv} {lenv : LcnfEnv}
    {impEnv : ImpEnv} {manyVars : List Nat} {tokId nextId : Nat}
    {curMem : GuestMem} {res : CicOutcome}
    (hce : CompileEnvWf Γ cenv manyVars tokId nextId)
    (hsim : SimEnv Γ liveTok env cenv lenv tokId curMem nextId)
    (himp : EnvRelImp manyVars tokId lenv impEnv curMem)
    (heval : evalCic fuelCic env e = res)
    (hres : match res with
      | .ok (.state _ _) | .abort _ _ | .trap _ => True
      | _ => False) :
    checkLinearToken tokId (lowerCicToLcnf cenv tokId nextId e) manyVars = true ∧
    ∃ fuelLcnf, ∀ fuel ≥ fuelLcnf,
      evalLcnf fuel lenv [] (lowerCicToLcnf cenv tokId nextId e) = cicOutcomeToLcnf res ∧
      evalLcnf fuel lenv [] (eraseZeroQtyCode [] (lowerCicToLcnf cenv tokId nextId e)) = cicOutcomeToLcnf res ∧
      evalLcnfImp fuel impEnv [] curMem (lowerCicToLcnf cenv tokId nextId e) = cicOutcomeToLcnf res := by
  have hck := lowerCicToLcnf_checkLinearToken e hty hce
  have hckCode : checkQttLinearCode manyVars tokId [] (lowerCicToLcnf cenv tokId nextId e) = true := by
    unfold checkLinearToken at hck
    exact (Bool.and_eq_true _ _ |>.mp hck).2
  have hneLcnf : cicOutcomeToLcnf res ≠ .outOfFuel := by
    cases res with
    | ok v => cases v <;> simp [cicOutcomeToLcnf] at hres ⊢
    | abort _ _ | trap _ => simp [cicOutcomeToLcnf]
    | outOfFuel | typeError => exact False.elim hres
  obtain ⟨fuelLcnf, hsound⟩ := lowerCicToLcnf_sound e hty hsim heval hres
  refine ⟨hck, fuelLcnf, fun fuel hge => ?_⟩
  have h1 := hsound fuel hge
  have h2 : evalLcnf fuel lenv [] (eraseZeroQtyCode [] (lowerCicToLcnf cenv tokId nextId e)) =
      cicOutcomeToLcnf res :=
    lcnf_zero_erasure_sound fuel manyVars tokId [] lenv lenv [] []
      (lowerCicToLcnf cenv tokId nextId e) (cicOutcomeToLcnf res) hckCode
      ⟨fun _ _ => rfl, rfl⟩ .nil h1 hneLcnf
  have h3 : evalLcnfImp fuel impEnv [] curMem (lowerCicToLcnf cenv tokId nextId e) =
      cicOutcomeToLcnf res := by
    rw [← checkLinearToken_sound fuel manyVars tokId [] lenv impEnv [] [] curMem
      (lowerCicToLcnf cenv tokId nextId e) hckCode himp .nil, h1]
  exact ⟨h1, h2, h3⟩

#trjitt_verify_axioms Trjitt.Lcnf.CicSound.lowerCicToLcnf_erased_and_imp_sound

/-! ### 8. Negative Falsifiability Tooth: Fordism `Sort 1` Data Erasure Is Unsound -/

/-- Concrete well-typed CIC witness program exercising the `Sort 0` vs `Sort 1` QTT boundary:
    ```
    ((fun (flag : U64) (_pf : Prop) (tok : GuestMem) =>
        if flag == 0 then mkState 100 tok else mkState 200 tok)
      1 (proofWitness 42 []) tok0)
    ```
    - `flag : CicSort.data .u64` lives in `Sort 1` (`Type 0`) and is bound to `1`.
    - `_pf : CicSort.prop` lives in `Sort 0` (`Prop`) and is safely erased!
    - `tok : CicSort.data .mem` lives in `Sort 1` (linear `.one` state token). -/
def fordismWitnessProg : CicExpr :=
  .app (.data .mem)
    (.app .prop
      (.app (.data .u64)
        (.lam 1 (.data .u64)
          (.lam 2 .prop
            (.lam 3 (.data .mem)
              (.ite (.data .stateU64)
                (.cmpOp .eq (.var 1) (.litU64 0))
                (.mkState (.litU64 100) (.var 3))
                (.mkState (.litU64 200) (.var 3))))))
        (.litU64 1))
      (.proofWitness 42 []))
    (.var 0)

theorem fordismWitnessProg_hasType :
    CicHasType CicCtx.empty (some 0) true fordismWitnessProg (.base (.data .stateU64)) := by
  refine .appMem .varMem ?_
  refine .appProp (.proofWitness (fun _ h => by cases h)) ?_
  refine .appPureData rfl .litU64 ?_
  refine .lamPure rfl (by decide) ?_
  refine .lamPure rfl (by decide) ?_
  refine .lamMem (by simp) ?_
  refine .ite rfl (.cmpOp (.varPure (by simp) rfl) .litU64) ?_ ?_
  · exact .mkState .litU64 .varMem
  · exact .mkState .litU64 .varMem

/-- **Landmark Theorem 2 — Fordism Negative Falsifiability Tooth (`fordism_data_erasure_unsound`):**
    Proves concretely on the well-typed `CicExpr` `fordismWitnessProg` that:
    1. `evalCic` returns `.ok (.state 200 mem0)` (and `lowerCicToLcnf` with `.soundPropOnly`
       agrees identically: `.ok 200 mem0` AND `checkLinearToken = true`, even though the
       `Sort 0` proof `_pf` was completely erased!).
    2. **Fordism Bug Variant 1 (`.buggyEraseDataToErased`)**: If the compiler mistakenly marks
       the `Sort 1` `u64` binder `flag` as `LcnfQty.zero` + `.erased`, `checkLinearToken`
       REJECTS it (`false`) and `evalLcnf` returns `.typeError ≠ .ok 200 mem0`!
    3. **Fordism Bug Variant 2 (`.buggyCollapseDataToZero`)**: Even if a Fordism compiler tries
       to avoid `.typeError` by collapsing erased `Sort 1` inhabitants to canonical `0`
       (applying `Sort 1` proof-irrelevance `1 ≡ 0`), `evalLcnf` returns `.ok 100 mem0 ≠ .ok 200 mem0`!
    Together with `lowerCicToLcnf_sound`, this proves our `Sort 0` vs `Sort 1` QTT erasure
    boundary is BOTH **sound** AND **tight**! -/
theorem fordism_data_erasure_unsound (mem0 : GuestMem) :
    let env0 : CicEnv := CicEnv.empty.set 0 (.mem mem0)
    let lenv0 : LcnfEnv := LcnfEnv.empty.set 0 (.memTok mem0)
    let soundCode := lowerCicToLcnf CicCompileEnv.empty 0 1 fordismWitnessProg
    let buggyErasedCode := lowerCicToLcnfWithPolicy .buggyEraseDataToErased CicCompileEnv.empty 0 1 fordismWitnessProg
    let buggyCollapsedCode := lowerCicToLcnfWithPolicy .buggyCollapseDataToZero CicCompileEnv.empty 0 1 fordismWitnessProg
    CicHasType CicCtx.empty (some 0) true fordismWitnessProg (.base (.data .stateU64)) ∧
    evalCic 32 env0 fordismWitnessProg = .ok (.state 200 mem0) ∧
    checkLinearToken 0 soundCode [] = true ∧
    evalLcnf 32 lenv0 [] soundCode = .ok 200 mem0 ∧
    checkLinearToken 0 buggyErasedCode [] = false ∧
    evalLcnf 32 lenv0 [] buggyErasedCode = .typeError ∧
    evalLcnf 32 lenv0 [] buggyCollapsedCode = .ok 100 mem0 ∧
    evalLcnf 32 lenv0 [] buggyErasedCode ≠ cicOutcomeToLcnf (evalCic 32 env0 fordismWitnessProg) ∧
    evalLcnf 32 lenv0 [] buggyCollapsedCode ≠ cicOutcomeToLcnf (evalCic 32 env0 fordismWitnessProg) := by
  intro env0 lenv0 soundCode buggyErasedCode buggyCollapsedCode
  have hcic : evalCic 32 env0 fordismWitnessProg = .ok (.state 200 mem0) := by
    simp [evalCic, fordismWitnessProg, env0, evalJcc64, CicCmpOp.toJmpCond]
  have hsound : evalLcnf 32 lenv0 [] soundCode = .ok 200 mem0 := by
    simp [soundCode, lowerCicToLcnf, lowerCicToLcnfWithPolicy, lowerCont, fordismWitnessProg,
      allocJpParams, packJpArgs, LoweredVal.asScalar, LoweredVal.asStateVal,
      evalLcnf, evalArgU64, evalArgMem, evalArg, evalPrimOp, evalJcc64,
      findJpWithTail, bindJpParams, lenv0, CicCmpOp.toPrimOp]
  have hckSound : checkLinearToken 0 soundCode [] = true := by decide
  have hckBug : checkLinearToken 0 buggyErasedCode [] = false := by decide
  have hbug1 : evalLcnf 32 lenv0 [] buggyErasedCode = .typeError := by
    simp [buggyErasedCode, lowerCicToLcnfWithPolicy, lowerCont, fordismWitnessProg,
      allocJpParams, packJpArgs, LoweredVal.asScalar, LoweredVal.asStateVal,
      evalLcnf, evalArgU64, evalArgMem, evalArg, evalPrimOp, evalJcc64,
      findJpWithTail, bindJpParams, lenv0, CicCmpOp.toPrimOp]
  have hbug2 : evalLcnf 32 lenv0 [] buggyCollapsedCode = .ok 100 mem0 := by
    simp [buggyCollapsedCode, lowerCicToLcnfWithPolicy, lowerCont, fordismWitnessProg,
      allocJpParams, packJpArgs, LoweredVal.asScalar, LoweredVal.asStateVal,
      evalLcnf, evalArgU64, evalArgMem, evalArg, evalPrimOp, evalJcc64,
      findJpWithTail, bindJpParams, lenv0, CicCmpOp.toPrimOp]
  refine ⟨fordismWitnessProg_hasType, hcic, hckSound, hsound, hckBug, hbug1, hbug2, ?_, ?_⟩
  · rw [hbug1, hcic]; simp [cicOutcomeToLcnf]
  · rw [hbug2, hcic]; simp [cicOutcomeToLcnf]

#trjitt_verify_axioms Trjitt.Lcnf.CicSound.fordism_data_erasure_unsound

/-! ### 9. Concrete Non-Vacuity Witness: Solana Vault Deposit in `CicExpr` -/

/-- Realistic Solana vault deposit contract authored directly in `CicExpr`:
    - Free params: `var 0` = vault address (`u64`), `var 1` = deposit amount (`u64`),
      `var 2` = cap (`u64`), `var 3` = `Sort 0` proof witness (`amt ≤ cap`), `var 4` = linear `GuestMem`
    - Binds a value-dependent `Sort 0` proof `letE 10 .prop (proofWitness 7 [0, 1, 2])`
    - Calls a curried helper taking `(amt : u64) → (h : Prop) → (tok : GuestMem) → (u64 × GuestMem)`
    - Loads current balance from `[addr + 0]` via `memLoad`, checks overflow via `assertGuard`,
      computes `newBal = oldBal + amt`, stores `newBal` to `[addr + 0]` via `memStore`,
      and dispatches via `casesSum` (emitting a `jpDecl` join point!) returning `(newBal, mem1)`. -/
def cicVaultDepositExpr : CicExpr :=
  .letE 10 .prop (.proofWitness 7 [0, 1, 2])
    (.app (.data .mem)
      (.app .prop
        (.app (.data .u64)
          (.lam 11 (.data .u64)
            (.lam 12 .prop
              (.lam 13 (.data .mem)
                (.letState 14 15 (.memLoad .b8 (.var 0) 0 (.var 13))
                  (.letE 16 (.data .u64) (.primOp .add64 (.var 14) (.var 11))
                    (.assertGuard .ge (.var 16) (.var 14) 1 (.var 15) 17
                      (.letE 18 (.data .mem) (.memStore .b8 (.var 0) 0 (.var 16) (.var 17))
                        (.casesSum (.data .stateU64)
                          (.ite (.data .sumU64)
                            (.cmpOp .le (.var 11) (.var 2))
                            (.inl (.var 16))
                            (.inr (.litU64 2)))
                          19 (.mkState (.var 19) (.var 18))
                          20 (.abortWith 2 (.var 18))))))))))
          (.var 1))
        (.var 10))
      (.var 4))

def cicVaultDepositCtx : CicCtx :=
  (((CicCtx.empty.set 0 (.data .u64)).set 1 (.data .u64)).set 2 (.data .u64)).set 3 .prop

theorem cicVaultDepositExpr_hasType :
    CicHasType cicVaultDepositCtx (some 4) true cicVaultDepositExpr (.base (.data .stateU64)) := by
  refine .letProp (by decide) (.proofWitness fun d hd => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact ⟨.data .u64, by decide, rfl⟩
  refine .appMem .varMem ?_
  refine .appProp (.varPure (by simp) rfl) ?_
  refine .appPureData rfl (.varPure (by simp [cicVaultDepositCtx]) rfl) ?_
  refine .lamPure rfl (by decide) ?_
  refine .lamPure rfl (by decide) ?_
  refine .lamMem (by simp [cicVaultDepositCtx]) ?_
  refine .letState (by decide) (by simp [cicVaultDepositCtx])
    (.memLoad (.varPure (by simp [cicVaultDepositCtx]) rfl) .varMem) ?_
  refine .letPureData rfl (by decide)
    (.primOp (Or.inl rfl)
      (.varPure (by simp) rfl)
      (.varPure (by simp) rfl)) ?_
  refine .assertGuard (by simp [cicVaultDepositCtx])
    (.varPure (by simp) rfl)
    (.varPure (by simp) rfl)
    .varMem ?_
  refine .letMem (by simp [cicVaultDepositCtx])
    (.memStore
      (.varPure (by simp [cicVaultDepositCtx]) rfl)
      (.varPure (by simp) rfl)
      .varMem) ?_
  refine .casesSum rfl (by decide) (by decide)
    (.ite rfl
      (.cmpOp
        (.varPure (by simp) rfl)
        (.varPure (by simp [cicVaultDepositCtx]) rfl))
      (.inl (.varPure (by simp) rfl))
      (.inr .litU64))
    (.mkState (.varPure (by simp) rfl) .varMem)
    (.abortWith .varMem)

/-- Top-level lowered `Except` result for `cicVaultDepositExpr`. -/
def cicVaultDepositFunRes : Except CicFunParamError LcnfFun :=
  lowerCicFun "cic_vault_deposit"
    [(0, .data .u64), (1, .data .u64), (2, .data .u64), (3, .prop), (4, .data .mem)]
    4 cicVaultDepositExpr

/-- Unwrapped top-level lowered `LcnfFun` for `cicVaultDepositExpr`. -/
def cicVaultDepositFun : LcnfFun :=
  match cicVaultDepositFunRes with
  | .ok f => f
  | .error _ => { name := "unreachable", params := [], body := .abortWith 0 .erased }

/-- Concrete non-vacuity witness: `cicVaultDepositExpr` is well-typed, compiles via
    `lowerCicFun` to a QTT/linear-verified `LcnfFun` (`checkQttLinearFun = true`), and executing
    it on a real 4-region Solana `GuestMem` (initial balance `1000`, deposit `250`, cap `500`)
    yields `.ok 1250 mem1` identically across `evalCic`, `evalLcnf`, `.zero`-erased
    `eraseZeroQtyFun`, and in-place `evalLcnfImp`! -/
theorem cicVaultDeposit_nonVacuous_witness :
    CicHasType cicVaultDepositCtx (some 4) true cicVaultDepositExpr (.base (.data .stateU64)) ∧
    cicVaultDepositFunRes = .ok cicVaultDepositFun ∧
    checkQttLinearFun cicVaultDepositFun = true ∧
    ∃ (mem0 mem1 : GuestMem),
      let env0 : CicEnv :=
        ((((CicEnv.empty.set 0 (.u64 0x400000000)).set 1 (.u64 250)).set 2 (.u64 500)).set 3
          (.proof (.witness 0 [250, 500]))).set 4 (.mem mem0)
      evalCic 64 env0 cicVaultDepositExpr = .ok (.state 1250 mem1) ∧
      evalLcnfFun 64 cicVaultDepositFun [0x400000000, 250, 500] mem0 = .ok 1250 mem1 ∧
      evalLcnfFun 64 (eraseZeroQtyFun cicVaultDepositFun) [0x400000000, 250, 500] mem0 = .ok 1250 mem1 ∧
      evalLcnfImpFun 64 cicVaultDepositFun [0x400000000, 250, 500] mem0 = .ok 1250 mem1 ∧
      mem1.load .b8 0x400000000 = some 1250 := by
  have hresOk : cicVaultDepositFunRes = .ok cicVaultDepositFun := rfl
  have hckFun : checkQttLinearFun cicVaultDepositFun = true := by decide
  let initBytes : ByteArray :=
    ByteArray.mk #[0xE8, 0x03, 0, 0, 0, 0, 0, 0] -- 1000 = 0x03E8 LE
  let mem0 : GuestMem :=
    { rodata := { vaddr := 0x100000000, data := ByteArray.empty, writable := false }
      stack  := { vaddr := 0x200000000, data := ByteArray.empty, writable := true }
      heap   := { vaddr := 0x300000000, data := ByteArray.empty, writable := true }
      input  := { vaddr := 0x400000000, data := initBytes, writable := true } }
  let env0 : CicEnv :=
    ((((CicEnv.empty.set 0 (.u64 0x400000000)).set 1 (.u64 250)).set 2 (.u64 500)).set 3
      (.proof (.witness 0 [250, 500]))).set 4 (.mem mem0)
  let mem1 : GuestMem := (mem0.store .b8 0x400000000 1250).getD mem0
  have hload1 : mem1.load .b8 0x400000000 = some 1250 := by decide +kernel
  have hstEq : mem0.store .b8 0x400000000 1250 = some mem1 := by
    have hst : (mem0.store .b8 0x400000000 1250).isSome = true := by decide +kernel
    cases hm : mem0.store .b8 0x400000000 1250 with
    | none => simp [hm] at hst
    | some m => simp [mem1, hm]
  have hld0 : mem0.load .b8 0x400000000 = some 1000 := by decide +kernel
  have haddr : (0x400000000 + Int64.toUInt64 0 : UInt64) = 0x400000000 := by decide
  have hcic : evalCic 64 env0 cicVaultDepositExpr = .ok (.state 1250 mem1) := by
    simp [evalCic, cicVaultDepositExpr, env0, effMemAddr, haddr, hld0, hstEq,
      evalPrimOp, evalJcc64, CicCmpOp.toJmpCond]
  have hfnEq : cicVaultDepositFun =
      { name := "cic_vault_deposit",
        params := [⟨0, .many⟩, ⟨1, .many⟩, ⟨2, .many⟩, ⟨3, .zero⟩, ⟨4, .one⟩],
        body := lowerCicToLcnf
          ((((CicCompileEnv.empty.set 3 .erased).set 2 (.scalar (.var 2))).set 1 (.scalar (.var 1))).set 0 (.scalar (.var 0)))
          4 5 cicVaultDepositExpr } := rfl
  have himp : evalLcnfImpFun 64 cicVaultDepositFun [0x400000000, 250, 500] mem0 = .ok 1250 mem1 := by
    rw [hfnEq]
    simp [evalLcnfImpFun, initImpFunEnv, initImpFunEnvAux, lowerCicToLcnf, lowerCicToLcnfWithPolicy,
      lowerCont, cicVaultDepositExpr, allocJpParams, packJpArgs, LoweredVal.asScalar, LoweredVal.asSum,
      LoweredVal.asStateVal, evalLcnfImp, evalImpArg, effMemAddr, haddr, hld0, hstEq,
      evalPrimOp, evalJcc64, CicCmpOp.toJmpCond, CicCmpOp.toPrimOp, findImpJpWithTail, bindImpJpParams]
  have hlcnf : evalLcnfFun 64 cicVaultDepositFun [0x400000000, 250, 500] mem0 = .ok 1250 mem1 := by
    rw [checkLinearToken_fun_sound_default cicVaultDepositFun hckFun 64 [0x400000000, 250, 500] mem0]
    exact himp
  have herased : evalLcnfFun 64 (eraseZeroQtyFun cicVaultDepositFun) [0x400000000, 250, 500] mem0 = .ok 1250 mem1 := by
    exact lcnf_zero_erasure_fun_sound cicVaultDepositFun hckFun 64 [0x400000000, 250, 500] mem0
      (fun _ => some .erased) (.ok 1250 mem1) hlcnf (by intro h; cases h)
  exact ⟨cicVaultDepositExpr_hasType, hresOk, hckFun, mem0, mem1, hcic, hlcnf, herased, himp, hload1⟩

#trjitt_verify_axioms Trjitt.Lcnf.CicSound.cicVaultDeposit_nonVacuous_witness

/-! ### 10. Non-Vacuity Witnesses for Compound Top-Level Params & Typed Error Rejection -/

/-- Compound-parameter DSL contract taking top-level `.pairU64` (`id 0`), `.sumU64` (`id 1`),
    `.prop` (`id 2`), and linear `.mem` (`id 3`). Computes `fst p + snd p + payload` when `s = inl`
    or `fst p + payload` when `s = inr`. Exercises `buildCicFunParams` unpacking compound
    parameters into distinct fresh `.many` LCNF parameters without silent drops! -/
def cicCompoundParamsExpr : CicExpr :=
  .casesSum (.data .stateU64) (.var 1)
    10 (.mkState (.primOp .add64 (.primOp .add64 (.fst (.var 0)) (.snd (.var 0))) (.var 10)) (.var 3))
    11 (.mkState (.primOp .add64 (.fst (.var 0)) (.var 11)) (.var 3))

def cicCompoundParamsList : List (Nat × CicSort) :=
  [(0, .data .pairU64), (1, .data .sumU64), (2, .prop), (3, .data .mem)]

def cicCompoundParamsFunRes : Except CicFunParamError LcnfFun :=
  lowerCicFun "cic_compound_params" cicCompoundParamsList 3 cicCompoundParamsExpr

def cicCompoundParamsFun : LcnfFun :=
  match cicCompoundParamsFunRes with
  | .ok f => f
  | .error _ => { name := "unreachable", params := [], body := .abortWith 0 .erased }

/-- Concrete non-vacuity witness: top-level `.pairU64` and `.sumU64` parameters typecheck,
    lower cleanly via `lowerCicFun`, pass `checkQttLinearFun` (both via `lowerCicFun_checkQttLinear`
    and concretely), and evaluate identically across `evalCic` and `evalLcnfFun` on BOTH `inl`
    and `inr` inputs! -/
theorem cicCompoundParams_nonVacuous_witness (mem0 : GuestMem) :
    CicHasType (buildCicCtx cicCompoundParamsList) (some 3) true
      cicCompoundParamsExpr (.base (.data .stateU64)) ∧
    cicCompoundParamsFunRes = .ok cicCompoundParamsFun ∧
    checkQttLinearFun cicCompoundParamsFun = true ∧
    -- `pair (10, 20)` + `inl 5` → `10 + 20 + 5 = 35`
    evalCic 32 ((((CicEnv.empty.set 0 (.pair 10 20)).set 1 (.sum false 5)).set 2 (.proof (.witness 0 []))).set 3 (.mem mem0))
      cicCompoundParamsExpr = .ok (.state 35 mem0) ∧
    evalLcnfFun 32 cicCompoundParamsFun [10, 20, 0, 5] mem0 = .ok 35 mem0 ∧
    -- `pair (10, 20)` + `inr 7` → `10 + 7 = 17`
    evalCic 32 ((((CicEnv.empty.set 0 (.pair 10 20)).set 1 (.sum true 7)).set 2 (.proof (.witness 0 []))).set 3 (.mem mem0))
      cicCompoundParamsExpr = .ok (.state 17 mem0) ∧
    evalLcnfFun 32 cicCompoundParamsFun [10, 20, 1, 7] mem0 = .ok 17 mem0 := by
  have hty : CicHasType (buildCicCtx cicCompoundParamsList) (some 3) true
      cicCompoundParamsExpr (.base (.data .stateU64)) := by
    refine .casesSum rfl (by decide) (by decide)
      (.varPure rfl rfl)
      (.mkState
        (.primOp (Or.inl rfl)
          (.primOp (Or.inl rfl)
            (.fst (.varPure rfl rfl))
            (.snd (.varPure rfl rfl)))
          (.varPure (by simp) rfl))
        .varMem)
      (.mkState
        (.primOp (Or.inl rfl)
          (.fst (.varPure rfl rfl))
          (.varPure (by simp) rfl))
        .varMem)
  have hresOk : cicCompoundParamsFunRes = .ok cicCompoundParamsFun := rfl
  have hck : checkQttLinearFun cicCompoundParamsFun = true :=
    lowerCicFun_checkQttLinear _ _ _ _ cicCompoundParamsFun hresOk hty
  have hcicL :
      evalCic 32 ((((CicEnv.empty.set 0 (.pair 10 20)).set 1 (.sum false 5)).set 2 (.proof (.witness 0 []))).set 3 (.mem mem0))
        cicCompoundParamsExpr = .ok (.state 35 mem0) := by
    simp [evalCic, cicCompoundParamsExpr, evalPrimOp]
  have hcicR :
      evalCic 32 ((((CicEnv.empty.set 0 (.pair 10 20)).set 1 (.sum true 7)).set 2 (.proof (.witness 0 []))).set 3 (.mem mem0))
        cicCompoundParamsExpr = .ok (.state 17 mem0) := by
    simp [evalCic, cicCompoundParamsExpr, evalPrimOp]
  exact ⟨hty, hresOk, hck, hcicL, rfl, hcicR, rfl⟩

/-- Explicit typed rejection witness: unsupported `.stateU64` top-level parameters and duplicate
    parameter IDs are cleanly rejected by `lowerCicFun` rather than silently dropped! -/
theorem cicUnsupportedStateParam_rejected :
    lowerCicFun "bad_state_param" [(0, .data .stateU64), (1, .data .mem)] 1 (.mkState (.litU64 0) (.var 1)) =
      .error (.unsupportedParamSort 0 (.data .stateU64)) ∧
    lowerCicFun "dup_param_id" [(0, .data .u64), (0, .data .mem)] 0 (.mkState (.var 0) (.var 0)) =
      .error (.duplicateParamId 0) :=
  ⟨rfl, rfl⟩

#trjitt_verify_axioms Trjitt.Lcnf.CicSound.cicCompoundParams_nonVacuous_witness
#trjitt_verify_axioms Trjitt.Lcnf.CicSound.cicUnsupportedStateParam_rejected

end Trjitt.Lcnf.CicSound

