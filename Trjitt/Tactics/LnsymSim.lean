import Lean
import Arm.Exec
import Trjitt.Tactics.Core

/-!
# Metaprogrammed Symbolic Stepper & Decoder Tactic for `leanprover/LNSym` (`Trjitt.Tactics.LnsymSim`)

Custom `Lean.Elab.Tactic` and `MetaM` proof automation specifically tailored to
Amazon `awslabs` / Lean FRO's `LNSym` ARMv8-A operational semantics (`ArmState`,
`decode_raw_inst`, `exec_inst`, `stepi`, `run`).

All proof terms synthesized by these tactics are checked by the Lean kernel under
the strict 3-axiom allowlist `[propext, Classical.choice, Quot.sound]` — ZERO
`bv_decide`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`.

Provides:
1. `@[trjitt_lnsym_simp]` and `@[trjitt_lnsym_decode_simp]` extensible simp sets.
2. `ProgramLoadedAt s base words` & `wordsToProgram`: compositional instruction-memory
   predicate preserved across arbitrary `LNSym` `stepi` / `run` executions.
3. Pure-kernel NZCV flag theorems for `AddWithCarry x (~~~y) 1#1` (polymorphic over
   width `n`, replacing `bv_decide`-dependent flag lemmas).
4. `trjitt_lnsym_decode`: custom `MetaM` `simproc`-driven symbolic decoder tactic
   proving `∀ (rd rn rm : BitVec 5) (imm : ...), decode_raw_inst (encode... ) = some (...)`
   directly against `LNSym`'s `match_bv`-based `decode_raw_inst`.
5. `trjitt_lnsym_state_frame`: `MetaM` `StateField` non-interference solver for
   `r fld1 (w fld2 v s)` chains and `read_gpr_zr`/`write_gpr_zr` (`reg ≠ 31#5`).
6. `trjitt_lnsym_step` and `trjitt_lnsym_run`: single-step and multi-step symbolic
   `LNSym` execution tactics over `stepi` and `run k s`.
-/

register_simp_attr trjitt_lnsym_simp
register_simp_attr trjitt_lnsym_decode_simp

namespace Trjitt.Tactics.LnsymSim

open Lean Elab Tactic Meta
open BitVec

/-! ## 1. Pure-Kernel Bitfield Extraction & Inequality Witness Lemmas -/

section DecodeLemmas

theorem bv_beq_false_of_getLsbD_ne {w : Nat} (x c : BitVec w) (j : Nat)
    (h : x.getLsbD j ≠ c.getLsbD j) : (x == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  exact h (congrArg (fun b => b.getLsbD j) heq)

theorem bv_getLsbD_extractLsb'_setWidth_shiftLeft_false {k : Nat} (v : BitVec k)
    (s lo len j : Nat) (hdisj : lo + j < s ∨ s + k ≤ lo + j) :
    (((v.setWidth 32) <<< s).extractLsb' lo len).getLsbD j = false := by
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hj : j < len
  · by_cases h32 : lo + j < 32
    · rcases hdisj with h1 | h2
      · simp [hj, h32, h1]
      · by_cases hs : lo + j < s
        · simp [hj, h32, hs]
        · have hge : k ≤ lo + j - s := by omega
          have hv : v.getLsbD (lo + j - s) = false :=
            Trjitt.Tactics.bv_getLsbD_of_ge v hge
          simp [hj, h32, hs, hv]
    · simp [hj, h32]
  · simp [hj]

theorem bv_getLsbD_extractLsb'_setWidth_false {k : Nat} (v : BitVec k)
    (lo len j : Nat) (hdisj : k ≤ lo + j) :
    ((v.setWidth 32).extractLsb' lo len).getLsbD j = false := by
  have h := bv_getLsbD_extractLsb'_setWidth_shiftLeft_false v 0 lo len j (Or.inr (by omega))
  simpa using h

theorem bv_extractLsb'_setWidth_shiftLeft_sub {k : Nat} (v : BitVec k)
    (s lo len : Nat) (h1 : s ≤ lo) (h2 : lo + len ≤ s + k) (h3 : lo + len ≤ 32) :
    ((v.setWidth 32) <<< s).extractLsb' lo len = v.extractLsb' (lo - s) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h32 : lo + i < 32 := by omega
  have hns : ¬ (lo + i < s) := by omega
  have hsub : lo + i - s = lo - s + i := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        hi, h32, hns, hsub]

theorem bv_extractLsb'_setWidth_sub {k : Nat} (v : BitVec k)
    (lo len : Nat) (h2 : lo + len ≤ k) (h3 : lo + len ≤ 32) :
    (v.setWidth 32).extractLsb' lo len = v.extractLsb' lo len := by
  have h := bv_extractLsb'_setWidth_shiftLeft_sub v 0 lo len (Nat.zero_le lo) (by omega) h3
  simpa using h

theorem bv_getLsbD_or_false_right {w : Nat} (x y : BitVec w) (j : Nat) {b : Bool}
    (hx : x.getLsbD j = b) (hy : y.getLsbD j = false) :
    (x ||| y).getLsbD j = b := by
  simp [BitVec.getLsbD_or, hx, hy]

theorem bv_getLsbD_or_false_left {w : Nat} (x y : BitVec w) (j : Nat) {b : Bool}
    (hx : x.getLsbD j = false) (hy : y.getLsbD j = b) :
    (x ||| y).getLsbD j = b := by
  simp [BitVec.getLsbD_or, hx, hy]

theorem bv_getLsbD_or_both {w : Nat} (x y : BitVec w) (j : Nat) {bx by_ : Bool}
    (hx : x.getLsbD j = bx) (hy : y.getLsbD j = by_) :
    (x ||| y).getLsbD j = (bx || by_) := by
  simp [BitVec.getLsbD_or, hx, hy]

theorem bool_true_ne_false : true ≠ false := Bool.noConfusion
theorem bool_false_ne_true : false ≠ true := Bool.noConfusion

end DecodeLemmas

/-! ## 2. Custom `MetaM` `simproc`s for `LNSym` `decode_raw_inst` -/

section DecodeSimprocs

private def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  if let some n ← getNatValue? e then return some n
  if let some n ← (evalNat e).run then return some n
  let e' ← whnf e
  if let some n ← getNatValue? e' then return some n
  return none

private def mkKernelDecideTrue (prop : Expr) : MetaM (Option Expr) := do
  let some decInst ← synthInstance? (← mkAppM ``Decidable #[prop]) | return none
  withTransparency .all do
    let dec ← mkAppOptM ``Decidable.decide #[prop, decInst]
    if ← isDefEq dec (mkConst ``Bool.true) then
      let pf ← mkAppOptM ``of_decide_eq_true #[prop, decInst, ← mkEqRefl (mkConst ``Bool.true)]
      return some pf
    return none

private def matchExtend32? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.zeroExtend 3 then
    let args := e.getAppArgs
    some (args[0]!, args[2]!)
  else
    none

/-- `MetaM` `simproc` evaluating closed `BitVec.extractLsb' lo len c` to exact `BitVec.ofNat len v`
and handling shifted/unshifted sub-slices of 32-bit fields. -/
simproc_decl trjittLnsymExtractSimproc (BitVec.extractLsb' _ _ _) := fun e => do
  let args := e.getAppArgs
  if args.size != 4 then return .continue
  let wExpr := args[0]!
  let loExpr := args[1]!
  let lenExpr := args[2]!
  let xExpr := args[3]!
  let some lo ← getNatLit? loExpr | return .continue
  let some len ← getNatLit? lenExpr | return .continue
  -- Closed constant extraction (any width `w`):
  if !xExpr.hasFVar && !xExpr.hasMVar then
    if let some ⟨_, bvVal⟩ ← getBitVecValue? xExpr then
      let res := BitVec.extractLsb' lo len bvVal
      let rhs := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit len) (mkNatLit res.toNat)
      if ← withTransparency .all (isDefEq e rhs) then
        let pf ← withTransparency .all (mkEqRefl rhs)
        return .done { expr := rhs, proof? := some pf }
  -- 32-bit OR / shifted-field rules:
  if (← getNatLit? wExpr) != some 32 then return .continue
  if xExpr.isAppOfArity ``HOr.hOr 6 then
    let xArgs := xExpr.getAppArgs
    let pf ← mkAppM ``Trjitt.Tactics.bv_extractLsb'_or #[xArgs[4]!, xArgs[5]!, loExpr, lenExpr]
    let rhs ← mkAppM ``HOr.hOr #[
      ← mkAppM ``BitVec.extractLsb' #[loExpr, lenExpr, xArgs[4]!],
      ← mkAppM ``BitVec.extractLsb' #[loExpr, lenExpr, xArgs[5]!]]
    return .visit { expr := rhs, proof? := some pf }
  if xExpr.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    let sArgs := xExpr.getAppArgs
    let inner := sArgs[4]!
    let shiftExpr := sArgs[5]!
    if let some (kExpr, vExpr) := matchExtend32? inner then
      if let (some k, some s) := (← getNatLit? kExpr, ← getNatLit? shiftExpr) then
        if lo + len ≤ s || s + k ≤ lo then
          let disjProp ← mkAppM ``Or #[
            ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[loExpr, lenExpr], shiftExpr],
            ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[shiftExpr, kExpr], loExpr]]
          let some disjPf ← mkKernelDecideTrue disjProp | return .continue
          let pf ← mkAppOptM ``Trjitt.Tactics.bv_extractLsb'_setWidth_shiftLeft_disjoint
            #[kExpr, vExpr, shiftExpr, loExpr, lenExpr, disjPf]
          let zeroRhs := mkApp2 (mkConst ``BitVec.ofNat) lenExpr (mkNatLit 0)
          return .done { expr := zeroRhs, proof? := some pf }
        else if lo == s && len == k && s + k ≤ 32 then
          let bndProp ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[shiftExpr, kExpr], mkNatLit 32]
          let some bndPf ← mkKernelDecideTrue bndProp | return .continue
          let pf ← mkAppOptM ``Trjitt.Tactics.bv_extractLsb'_setWidth_shiftLeft_exact
            #[kExpr, vExpr, shiftExpr, bndPf]
          return .done { expr := vExpr, proof? := some pf }
        else if s ≤ lo && lo + len ≤ s + k && lo + len ≤ 32 then
          let p1 ← mkAppM ``LE.le #[shiftExpr, loExpr]
          let p2 ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[loExpr, lenExpr],
                                     ← mkAppM ``HAdd.hAdd #[shiftExpr, kExpr]]
          let p3 ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[loExpr, lenExpr], mkNatLit 32]
          let some pf1 ← mkKernelDecideTrue p1 | return .continue
          let some pf2 ← mkKernelDecideTrue p2 | return .continue
          let some pf3 ← mkKernelDecideTrue p3 | return .continue
          let pf ← mkAppOptM ``bv_extractLsb'_setWidth_shiftLeft_sub
            #[kExpr, vExpr, shiftExpr, loExpr, lenExpr, pf1, pf2, pf3]
          let subLo := mkNatLit (lo - s)
          let rhs ← mkAppM ``BitVec.extractLsb' #[subLo, lenExpr, vExpr]
          return .visit { expr := rhs, proof? := some pf }
  if let some (kExpr, vExpr) := matchExtend32? xExpr then
    if let some k ← getNatLit? kExpr then
      if k ≤ lo then
        let leProp ← mkAppM ``LE.le #[kExpr, loExpr]
        let some lePf ← mkKernelDecideTrue leProp | return .continue
        let pf ← mkAppOptM ``Trjitt.Tactics.bv_extractLsb'_setWidth_disjoint
          #[kExpr, vExpr, loExpr, lenExpr, lePf]
        let zeroRhs := mkApp2 (mkConst ``BitVec.ofNat) lenExpr (mkNatLit 0)
        return .done { expr := zeroRhs, proof? := some pf }
      else if lo == 0 && len == k && k ≤ 32 then
        let bndProp ← mkAppM ``LE.le #[kExpr, mkNatLit 32]
        let some bndPf ← mkKernelDecideTrue bndProp | return .continue
        let pf ← mkAppOptM ``Trjitt.Tactics.bv_extractLsb'_setWidth_exact #[kExpr, vExpr, bndPf]
        return .done { expr := vExpr, proof? := some pf }
  return .continue

/-- Try to prove `e.getLsbD j = b` for a bitvector OR-tree `e` whose symbolic fields
do not cover bit `j`. Returns `some (b, proof)`. -/
private partial def proveBitAt? (e : Expr) (j : Nat) : MetaM (Option (Bool × Expr)) := do
  -- Case 1: closed constant `BitVec w`
  if !e.hasFVar && !e.hasMVar then
    if let some ⟨_, bvVal⟩ ← getBitVecValue? e then
      let b := bvVal.getLsbD j
      let bExpr := if b then mkConst ``Bool.true else mkConst ``Bool.false
      let lhs ← mkAppM ``BitVec.getLsbD #[e, mkNatLit j]
      if ← withTransparency .all (isDefEq lhs bExpr) then
        let pf ← withTransparency .all (mkEqRefl bExpr)
        return some (b, pf)
  -- Case 2: OR tree `x ||| y`
  if e.isAppOfArity ``HOr.hOr 6 then
    let args := e.getAppArgs
    let some (bx, pfx) ← proveBitAt? args[4]! j | return none
    let some (by_, pfy) ← proveBitAt? args[5]! j | return none
    let b := bx || by_
    let pf ←
      if !by_ then
        mkAppM ``bv_getLsbD_or_false_right #[args[4]!, args[5]!, mkNatLit j, pfx, pfy]
      else if !bx then
        mkAppM ``bv_getLsbD_or_false_left #[args[4]!, args[5]!, mkNatLit j, pfx, pfy]
      else
        mkAppM ``bv_getLsbD_or_both #[args[4]!, args[5]!, mkNatLit j, pfx, pfy]
    return some (b, pf)
  -- Case 3: `BitVec.extractLsb' lo len ((v.setWidth 32) <<< s)` or `(v.setWidth 32)`
  if e.isAppOfArity ``BitVec.extractLsb' 4 then
    let args := e.getAppArgs
    let loExpr := args[1]!
    let lenExpr := args[2]!
    let xExpr := args[3]!
    let some lo ← getNatLit? loExpr | return none
    let some _ ← getNatLit? lenExpr | return none
    if xExpr.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
      let sArgs := xExpr.getAppArgs
      let inner := sArgs[4]!
      let shiftExpr := sArgs[5]!
      if let some (kExpr, vExpr) := matchExtend32? inner then
        if let (some k, some s) := (← getNatLit? kExpr, ← getNatLit? shiftExpr) then
          if lo + j < s || s + k ≤ lo + j then
            let disjProp ← mkAppM ``Or #[
              ← mkAppM ``LT.lt #[← mkAppM ``HAdd.hAdd #[loExpr, mkNatLit j], shiftExpr],
              ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[shiftExpr, kExpr],
                                 ← mkAppM ``HAdd.hAdd #[loExpr, mkNatLit j]]]
            let some disjPf ← mkKernelDecideTrue disjProp | return none
            let pf ← mkAppOptM ``bv_getLsbD_extractLsb'_setWidth_shiftLeft_false
              #[kExpr, vExpr, shiftExpr, loExpr, lenExpr, mkNatLit j, disjPf]
            return some (false, pf)
    if let some (kExpr, vExpr) := matchExtend32? xExpr then
      if let some k ← getNatLit? kExpr then
        if k ≤ lo + j then
          let leProp ← mkAppM ``LE.le #[kExpr, ← mkAppM ``HAdd.hAdd #[loExpr, mkNatLit j]]
          let some lePf ← mkKernelDecideTrue leProp | return none
          let pf ← mkAppOptM ``bv_getLsbD_extractLsb'_setWidth_false
            #[kExpr, vExpr, loExpr, lenExpr, mkNatLit j, lePf]
          return some (false, pf)
  return none

/-- `MetaM` `simproc` for `(x == c)` on `BitVec w` where `c` is a concrete constant:
evaluates closed equalities and refutes symbolic-vs-constant equalities whenever
any non-symbolic bit position disagrees (e.g., overlapping `match_bv` decode guards). -/
simproc_decl trjittBvBeqConstSimproc ((_ : BitVec _) == (_ : BitVec _)) := fun e => do
  let args := e.getAppArgs
  if args.size != 4 then return .continue
  let ty := args[0]!
  if !ty.isAppOfArity ``BitVec 1 then return .continue
  let wExpr := ty.getAppArgs[0]!
  let some w ← getNatLit? wExpr | return .continue
  let lhs := args[2]!
  let rhs := args[3]!
  if rhs.hasFVar || rhs.hasMVar then return .continue
  let some ⟨_, rhsVal⟩ ← getBitVecValue? rhs | return .continue
  -- Closed case: direct kernel check
  if !lhs.hasFVar && !lhs.hasMVar then
    if let some ⟨_, lhsVal⟩ ← getBitVecValue? lhs then
      let b := lhsVal.toNat == rhsVal.toNat
      let bExpr := if b then mkConst ``Bool.true else mkConst ``Bool.false
      if ← withTransparency .all (isDefEq e bExpr) then
        let pf ← withTransparency .all (mkEqRefl bExpr)
        return .done { expr := bExpr, proof? := some pf }
  -- Symbolic case: search for a bit position `j < w` where `lhs.getLsbD j` is constant and differs from `rhs`.
  for j in [0:w] do
    if let some (bl, pfl) ← proveBitAt? lhs j then
      let br := rhsVal.getLsbD j
      if bl != br then
        let brExpr := if br then mkConst ``Bool.true else mkConst ``Bool.false
        let rhsBit ← mkAppM ``BitVec.getLsbD #[rhs, mkNatLit j]
        if ← withTransparency .all (isDefEq rhsBit brExpr) then
          let pfr ← withTransparency .all (mkEqRefl brExpr)
          let neBool := if bl then mkConst ``bool_true_ne_false else mkConst ``bool_false_ne_true
          -- Construct `lhs.getLsbD j ≠ rhs.getLsbD j` via `pfl` and `pfr`:
          let hNe ← mkAppM ``Eq.trans #[pfl, ← mkAppM ``Eq.symm #[pfr]] |> fun _ => do
            -- Prove `lhs.getLsbD j = rhs.getLsbD j → False`
            let eqTy ← mkEq (← mkAppM ``BitVec.getLsbD #[lhs, mkNatLit j]) rhsBit
            withLocalDeclD `h eqTy fun h => do
              let h1 ← mkEqTrans (← mkEqSymm pfl) (← mkEqTrans h pfr)
              let hFalse := mkApp neBool h1
              mkLambdaFVars #[h] hFalse
          let pf ← mkAppOptM ``bv_beq_false_of_getLsbD_ne #[wExpr, lhs, rhs, mkNatLit j, hNe]
          return .done { expr := mkConst ``Bool.false, proof? := some pf }
  return .continue

end DecodeSimprocs

/-! ## 3. `trjitt_lnsym_decode` Tactic -/

/-- `trjitt_lnsym_decode`: pure-kernel `Elab.Tactic` that symbolically certifies
`decode_raw_inst word = some inst` for parameterized 32-bit ARMv8-A instruction words
(`∀ rd rn rm imm ...`) directly against `LNSym`'s `decode_raw_inst`. -/
elab "trjitt_lnsym_decode" : tactic => do
  -- Phase 1: Unfold `decode_raw_inst` and dispatch on `op1` (`bits [28:25]`) so only
  -- the single matching instruction-class decoder is unfolded.
  evalTactic (← `(tactic|
    simp only [
      decode_raw_inst,
      trjitt_lnsym_decode_simp,
      Trjitt.Tactics.bv_zeroExtend_eq_setWidth,
      Trjitt.Tactics.bv_extractLsb'_or,
      trjittLnsymExtractSimproc,
      BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero,
      BitVec.reduceEq, BitVec.reduceNe,
      trjittBvBeqConstSimproc,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      ite_true, ite_false]))
  if (← getUnsolvedGoals).isEmpty then return
  -- Phase 2: Unfold the selected subclass decoder and discharge every `match_bv` guard
  -- and symbolic field extraction.
  evalTactic (← `(tactic|
    simp only [
      decode_data_proc_imm, decode_data_proc_reg, decode_branch, decode_ldst_inst,
      trjitt_lnsym_decode_simp,
      Trjitt.Tactics.bv_zeroExtend_eq_setWidth,
      Trjitt.Tactics.bv_extractLsb'_or,
      trjittLnsymExtractSimproc,
      BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero,
      BitVec.reduceEq, BitVec.reduceNe,
      trjittBvBeqConstSimproc,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      ite_true, ite_false]))
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic| try rfl))

/-! ## 4. Compositional `ProgramLoadedAt` Predicate & `LNSym` Program Invariance -/

section ProgramLoading

/-- All 32-bit words in `words` are loaded in `s.program` at consecutive 4-byte addresses
starting at `base`: `fetch_inst (base + 4 * i) s = some words[i]`. -/
def ProgramLoadedAt (s : ArmState) (base : BitVec 64) (words : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (hi : i < words.length),
    fetch_inst (base + BitVec.ofNat 64 (4 * i)) s = some words[i]

theorem ProgramLoadedAt.of_program_eq {s1 s2 : ArmState} {base : BitVec 64}
    {words : List (BitVec 32)} (hp : s2.program = s1.program)
    (h : ProgramLoadedAt s1 base words) : ProgramLoadedAt s2 base words := by
  intro i hi
  have h1 := h i hi
  rwa [fetch_inst_from_program, hp, ← fetch_inst_from_program]

theorem ProgramLoadedAt.fetch_zero {s : ArmState} {base : BitVec 64}
    {w : BitVec 32} {ws : List (BitVec 32)}
    (h : ProgramLoadedAt s base (w :: ws)) :
    fetch_inst base s = some w := by
  have h0 := h 0 (Nat.zero_lt_succ ws.length)
  simpa using h0

theorem ProgramLoadedAt.fetch_at {s : ArmState} {base : BitVec 64}
    {words : List (BitVec 32)} (h : ProgramLoadedAt s base words)
    (i : Nat) (hi : i < words.length) :
    fetch_inst (base + BitVec.ofNat 64 (4 * i)) s = some words[i] :=
  h i hi

theorem ProgramLoadedAt.tail {s : ArmState} {base : BitVec 64}
    {w : BitVec 32} {ws : List (BitVec 32)}
    (h : ProgramLoadedAt s base (w :: ws)) :
    ProgramLoadedAt s (base + 4#64) ws := by
  intro i hi
  have h1 := h (i + 1) (Nat.succ_lt_succ hi)
  have haddr : base + 4#64 + BitVec.ofNat 64 (4 * i) = base + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr]
  simpa using h1

theorem ProgramLoadedAt.append_left {s : ArmState} {base : BitVec 64}
    {w1 w2 : List (BitVec 32)}
    (h : ProgramLoadedAt s base (w1 ++ w2)) :
    ProgramLoadedAt s base w1 := by
  intro i hi
  have h1 := h i (by simp; omega)
  simpa [List.getElem_append_left hi] using h1

theorem ProgramLoadedAt.append_right {s : ArmState} {base : BitVec 64}
    {w1 w2 : List (BitVec 32)}
    (h : ProgramLoadedAt s base (w1 ++ w2)) :
    ProgramLoadedAt s (base + BitVec.ofNat 64 (4 * w1.length)) w2 := by
  intro i hi
  have h1 := h (w1.length + i) (by simp; omega)
  have haddr : base + BitVec.ofNat 64 (4 * w1.length) + BitVec.ofNat 64 (4 * i) =
      base + BitVec.ofNat 64 (4 * (w1.length + i)) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hmul : 4 * (w1.length + i) = 4 * w1.length + 4 * i := Nat.mul_add 4 w1.length i
    rw [hmul, ← Nat.add_mod]
  rw [haddr]
  have hge : ¬ (w1.length + i < w1.length) := by omega
  have hsub : w1.length + i - w1.length = i := Nat.add_sub_cancel_left w1.length i
  simpa [List.getElem_append_right (Nat.le_add_right w1.length i), hsub] using h1

/-- Build an `LNSym` `Program` association map loading `words` at `base, base+4, ...`. -/
def wordsToProgram (base : BitVec 64) : List (BitVec 32) → Program
  | [] => []
  | w :: ws => (base, w) :: wordsToProgram (base + 4#64) ws

theorem wordsToProgram_find?_eq_some (base : BitVec 64) (words : List (BitVec 32))
    (hlen : 4 * words.length < 2 ^ 64) :
    ∀ (i : Nat) (hi : i < words.length),
      (wordsToProgram base words).find? (base + BitVec.ofNat 64 (4 * i)) = some words[i] := by
  induction words generalizing base with
  | nil => intro i hi; simp at hi
  | cons w ws ih =>
    intro i hi
    cases i with
    | zero =>
      simp [wordsToProgram, Map.find?]
    | succ k =>
      have hk : k < ws.length := Nat.lt_of_succ_lt_succ hi
      have hne : base ≠ base + BitVec.ofNat 64 (4 * (k + 1)) := by
        intro heq
        have hzero : BitVec.ofNat 64 (4 * (k + 1)) = 0#64 := by
          have hsub := congrArg (fun x => x - base) heq
          have hcancel : base + BitVec.ofNat 64 (4 * (k + 1)) - base = BitVec.ofNat 64 (4 * (k + 1)) := by
            rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
          rw [BitVec.sub_self, hcancel] at hsub
          exact hsub.symm
        have htoNat := congrArg BitVec.toNat hzero
        simp only [BitVec.toNat_ofNat] at htoNat
        have hlt : 4 * (k + 1) < 2 ^ 64 := by
          simp only [List.length_cons] at hlen
          omega
        rw [Nat.mod_eq_of_lt hlt] at htoNat
        omega
      have haddr : base + BitVec.ofNat 64 (4 * (k + 1)) =
          (base + 4#64) + BitVec.ofNat 64 (4 * k) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      simp only [wordsToProgram, Map.find?, hne, ↓reduceIte, List.getElem_cons_succ]
      rw [haddr]
      exact ih (base + 4#64) (by simp only [List.length_cons] at hlen; omega) k hk

/-- Realizability theorem: loading any `words` (`4 * words.length < 2^64`) via `set_program`
satisfies `ProgramLoadedAt`. -/
theorem programLoadedAt_set_program (s : ArmState) (base : BitVec 64)
    (words : List (BitVec 32)) (hlen : 4 * words.length < 2 ^ 64) :
    ProgramLoadedAt (set_program s (wordsToProgram base words)) base words := by
  intro i hi
  rw [fetch_inst_from_program]
  exact wordsToProgram_find?_eq_some base words hlen i hi

/-- `LNSym`'s `w` preserves `ProgramLoadedAt`. -/
@[trjitt_arm64_simp]
theorem programLoadedAt_w {s : ArmState} {base : BitVec 64} {words : List (BitVec 32)}
    {fld : StateField} {v : state_value fld}
    (h : ProgramLoadedAt s base words) :
    ProgramLoadedAt (w fld v s) base words :=
  h.of_program_eq w_program

/-- `LNSym`'s `write_mem_bytes` preserves `ProgramLoadedAt`. -/
@[trjitt_arm64_simp]
theorem programLoadedAt_write_mem_bytes {s : ArmState} {base addr : BitVec 64}
    {words : List (BitVec 32)} {n : Nat} {val : BitVec (n * 8)}
    (h : ProgramLoadedAt s base words) :
    ProgramLoadedAt (write_mem_bytes n addr val s) base words :=
  h.of_program_eq (write_mem_bytes_program addr val)

end ProgramLoading

/-! ## 5. Pure-Kernel `LNSym` State & BitVec Simplification Rules -/

section LnsymPureLemmas

attribute [trjitt_arm64_simp]
  r_of_w_same r_of_w_different w_of_w_shadow fetch_inst_of_w w_program
  r_of_write_mem_bytes fetch_inst_of_write_mem_bytes write_mem_bytes_program
  read_gpr read_gpr_zr write_gpr write_gpr_zr
  read_pc write_pc read_err write_err read_flag write_flag write_pstate make_pstate
  StateField.GPR.injEq StateField.SFP.injEq StateField.FLAG.injEq
  fst_AddWithCarry_eq_add fst_AddWithCarry_eq_sub_neg
  BitVec.setWidth_eq BitVec.zeroExtend_eq_setWidth BitVec.truncate_eq_setWidth
  BitVec.add_zero BitVec.zero_add BitVec.sub_zero
  BitVec.or_zero BitVec.zero_or BitVec.and_zero BitVec.zero_and
  BitVec.not_not
  reduceCtorEq ite_true ite_false dite_true dite_false
  beq_self_eq_true Bool.true_and Bool.and_true Bool.false_and Bool.and_false

/-- Pure-kernel `Z` flag characterization of `SUBS`/`CMP` (`AddWithCarry x (~~~y) 1#1`). -/
theorem addWithCarry_sub_z_iff {n : Nat} (x y : BitVec n) :
    (AddWithCarry x (~~~y) 1#1).snd.z = 1#1 ↔ x = y := by
  have hfst : (AddWithCarry x (~~~y) 1#1).fst = x - y := by
    rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]
  unfold AddWithCarry make_pstate at hfst ⊢
  dsimp only at hfst ⊢
  rw [hfst]
  by_cases h : x - y = BitVec.zero n
  · simp only [h, ↓reduceIte, true_iff]
    have hsub : x - y = 0#n := h
    have := congrArg (· + y) hsub
    simpa [BitVec.sub_add_cancel] using this
  · simp only [h, ↓reduceIte]
    constructor
    · intro hc; exact absurd hc (by decide)
    · intro hxy; subst hxy; exact absurd (BitVec.sub_self x) h

/-- Pure-kernel `C` flag characterization of `SUBS`/`CMP` (`AddWithCarry x (~~~y) 1#1`):
on ARMv8-A subtraction `x - y`, `C = 1` iff no unsigned borrow (`y ≤ x`, i.e., `x ≥ y`). -/
theorem addWithCarry_sub_c_iff {n : Nat} (x y : BitVec n) :
    (AddWithCarry x (~~~y) 1#1).snd.c = 1#1 ↔ y ≤ x := by
  unfold AddWithCarry make_pstate
  dsimp only
  have hx : x.toNat < 2 ^ n := x.isLt
  have hy : y.toNat < 2 ^ n := y.isLt
  have hpow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsum :
      (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) (~~~y) +
        BitVec.zeroExtend (n + 1) 1#1).toNat =
      x.toNat + (2 ^ n - 1 - y.toNat) + 1 := by
    have h1 : (BitVec.zeroExtend (n + 1) 1#1).toNat = 1 := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : 1 % 2 ^ 1 = 1 := by decide
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hxm : (BitVec.zeroExtend (n + 1) x).toNat = x.toNat := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by omega)
    have hym : (BitVec.zeroExtend (n + 1) (~~~y)).toNat = 2 ^ n - 1 - y.toNat := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not]
      exact Nat.mod_eq_of_lt (by omega)
    have hsum12 : (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) (~~~y)).toNat =
        x.toNat + (2 ^ n - 1 - y.toNat) := by
      rw [BitVec.toNat_add, hxm, hym]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, hsum12, h1]
    exact Nat.mod_eq_of_lt (by omega)
  have heq_iff :
      (BitVec.zeroExtend (n + 1)
          (BitVec.zeroExtend n
            (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) (~~~y) +
              BitVec.zeroExtend (n + 1) 1#1)) =
        BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) (~~~y) +
          BitVec.zeroExtend (n + 1) 1#1) ↔ x.toNat < y.toNat := by
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at ht
      rw [hsum] at ht
      have hmod1 : (x.toNat + (2 ^ n - 1 - y.toNat) + 1) % 2 ^ n % 2 ^ (n + 1) =
          (x.toNat + (2 ^ n - 1 - y.toNat) + 1) % 2 ^ n :=
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos n)) hpow)
      rw [hmod1] at ht
      have hltmod : (x.toNat + (2 ^ n - 1 - y.toNat) + 1) % 2 ^ n < 2 ^ n :=
        Nat.mod_lt _ (Nat.two_pow_pos n)
      omega
    · intro hlt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      rw [hsum]
      have hsmall : x.toNat + (2 ^ n - 1 - y.toNat) + 1 < 2 ^ n := by omega
      rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (by omega)]
  by_cases hcond : BitVec.zeroExtend (n + 1)
      (BitVec.zeroExtend n
        (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) (~~~y) +
          BitVec.zeroExtend (n + 1) 1#1)) =
      BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) (~~~y) +
        BitVec.zeroExtend (n + 1) 1#1
  · simp only [hcond, ↓reduceIte]
    have hlt := heq_iff.mp hcond
    constructor
    · intro hc; exact absurd hc (by decide)
    · intro hle; have := BitVec.le_def.mp hle; omega
  · simp only [hcond, ↓reduceIte, true_iff]
    have hnotlt : ¬ (x.toNat < y.toNat) := fun h => hcond (heq_iff.mpr h)
    exact BitVec.le_def.mpr (by omega)

private theorem int_bmod_eq_self_of_range {a : Int} {h : Nat} (hh : 0 < h)
    (hlo : -(h : Int) ≤ a) (hhi : a < (h : Int)) :
    a.bmod (2 * h) = a := by
  rw [Int.bmod_def]
  have hdiv : (((2 * h : Nat) : Int) + 1) / 2 = (h : Int) := by omega
  rw [hdiv]
  by_cases hnonneg : 0 ≤ a
  · have hmod : a % (2 * h : Nat) = a := Int.emod_eq_of_lt hnonneg (by omega)
    rw [hmod]
    simp [hhi]
  · have hmod : a % (2 * h : Nat) = a + (2 * h : Nat) := by
      have h1 : (a + (2 * h : Nat)) % (2 * h : Nat) = a + (2 * h : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hmod]
    have hnotlt : ¬ (a + (2 * h : Nat) < (h : Int)) := by omega
    simp only [hnotlt, ↓reduceIte]
    omega

/-- Pure-kernel `N = V` characterization of `SUBS`/`CMP` (`AddWithCarry x (~~~y) 1#1`):
on ARMv8-A subtraction `x - y`, `N = V` iff `y.toInt ≤ x.toInt` (`BitVec.sle y x`). -/
theorem addWithCarry_sub_n_eq_v_iff {n : Nat} (hn : 1 ≤ n) (x y : BitVec n) :
    ((AddWithCarry x (~~~y) 1#1).snd.n = (AddWithCarry x (~~~y) 1#1).snd.v) ↔
    BitVec.sle y x := by
  have hres_eq : (AddWithCarry x (~~~y) 1#1).fst = x - y := by
    rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]
  unfold AddWithCarry make_pstate at hres_eq ⊢
  dsimp only at hres_eq ⊢
  rw [hres_eq]
  have hpow_nat : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.pow_succ, Nat.mul_comm]
  have hpow1_nat : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have htwo_pos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
  have htwo_n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h2n : ((2 ^ n : Nat) : Int) = 2 * ((2 ^ (n - 1) : Nat) : Int) := by
    omega
  have h2np1 : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
    omega
  have hpow_cast : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := by simp
  have hx_lo : -((2 ^ (n - 1) : Nat) : Int) ≤ x.toInt := by
    have := BitVec.le_toInt x; rw [hpow_cast]; exact this
  have hx_hi : x.toInt < ((2 ^ (n - 1) : Nat) : Int) := by
    have := BitVec.toInt_lt (x := x); rw [hpow_cast]; exact this
  have hy_lo : -((2 ^ (n - 1) : Nat) : Int) ≤ y.toInt := by
    have := BitVec.le_toInt y; rw [hpow_cast]; exact this
  have hy_hi : y.toInt < ((2 ^ (n - 1) : Nat) : Int) := by
    have := BitVec.toInt_lt (x := y); rw [hpow_cast]; exact this
  -- Helper: `(signExtend (n + 1) z).toInt = z.toInt`
  have hsext : ∀ (z : BitVec n), (BitVec.signExtend (n + 1) z).toInt = z.toInt := by
    intro z
    rw [BitVec.toInt_signExtend, Nat.min_eq_right (by omega)]
    rw [hpow_nat]
    have hz1 := BitVec.le_toInt z
    have hz2 := BitVec.toInt_lt (x := z)
    rw [← hpow_cast] at hz1 hz2
    exact int_bmod_eq_self_of_range htwo_pos (by omega) (by omega)
  -- Helper: `(~~~y).toInt = -y.toInt - 1`
  have hnot_toInt : (~~~y).toInt = -y.toInt - 1 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
    have hy_lt : y.toNat < 2 ^ n := y.isLt
    split <;> split <;> omega
  -- Compute `(signExtend (n+1) x + signExtend (n+1) (~~~y) + zeroExtend (n+1) 1#1).toInt = x.toInt - y.toInt`.
  have hssum_toInt :
      (BitVec.signExtend (n + 1) x + BitVec.signExtend (n + 1) (~~~y) +
        BitVec.zeroExtend (n + 1) 1#1).toInt = x.toInt - y.toInt := by
    have h1 : (BitVec.zeroExtend (n + 1) 1#1).toInt = 1 := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hm1 : 1 % 2 ^ 1 = 1 := by decide
      rw [hm1, Nat.mod_eq_of_lt (by omega)]
      have hlt2 : 2 * 1 < 2 ^ (n + 1) := by omega
      simp [hlt2]
    have hadd1 : (BitVec.signExtend (n + 1) x + BitVec.signExtend (n + 1) (~~~y)).toInt =
        x.toInt - y.toInt - 1 := by
      rw [BitVec.toInt_add, hsext x, hsext (~~~y), hnot_toInt, hpow1_nat]
      rw [int_bmod_eq_self_of_range htwo_n_pos (by omega) (by omega)]
      omega
    rw [BitVec.toInt_add, hadd1, h1, hpow1_nat]
    have heq : x.toInt - y.toInt - 1 + 1 = x.toInt - y.toInt := by omega
    rw [heq]
    exact int_bmod_eq_self_of_range htwo_n_pos (by omega) (by omega)
  -- `lsb (x - y) (n - 1) = 1#1 ↔ (x - y).toInt < 0`
  have hN_iff : lsb (x - y) (n - 1) = 1#1 ↔ (x - y).toInt < 0 := by
    have hmsb : (x - y).msb = (x - y).getLsbD (n - 1) := BitVec.msb_eq_getLsbD_last (x - y)
    have hmsb_neg : (x - y).msb = true ↔ (x - y).toInt < 0 := by
      rw [BitVec.toInt_eq_msb_cond]
      have hlt : (x - y).toNat < 2 ^ n := (x - y).isLt
      cases (x - y).msb <;> simp <;> omega
    rw [← hmsb_neg, hmsb]
    simp only [lsb]
    constructor
    · intro h
      have h0 := congrArg (fun b => b.getLsbD 0) h
      simpa [BitVec.getLsbD_extractLsb'] using h0
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [BitVec.getLsbD_extractLsb'] using h
  -- `(x - y).toInt` equals `(x.toInt - y.toInt).bmod (2^n)`:
  have hsub_toInt : (x - y).toInt = (x.toInt - y.toInt).bmod (2 ^ n) := BitVec.toInt_sub
  -- Split on the 3 disjoint ranges of `diff = x.toInt - y.toInt`:
  have hV_iff :
      (BitVec.signExtend (n + 1) (x - y) =
        BitVec.signExtend (n + 1) x + BitVec.signExtend (n + 1) (~~~y) +
          BitVec.zeroExtend (n + 1) 1#1) ↔
      (-((2 ^ (n - 1) : Nat) : Int) ≤ x.toInt - y.toInt ∧
       x.toInt - y.toInt < ((2 ^ (n - 1) : Nat) : Int)) := by
    rw [← BitVec.toInt_inj, hsext (x - y), hssum_toInt]
    constructor
    · intro heq
      have h1 := BitVec.le_toInt (x - y)
      have h2 := BitVec.toInt_lt (x := x - y)
      rw [← hpow_cast] at h1 h2
      omega
    · rintro ⟨hlo, hhi⟩
      rw [hsub_toInt, hpow_nat]
      exact int_bmod_eq_self_of_range htwo_pos hlo hhi
  simp only [BitVec.sle, decide_eq_true_eq]
  have hN_val : ∀ (b : BitVec 1), b = 0#1 ∨ b = 1#1 := fun b => by
    have := b.isLt
    rcases (show b.toNat = 0 ∨ b.toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq (by simp [h])
    · right; exact BitVec.eq_of_toNat_eq (by simp [h])
  by_cases hnoov :
      -((2 ^ (n - 1) : Nat) : Int) ≤ x.toInt - y.toInt ∧
      x.toInt - y.toInt < ((2 ^ (n - 1) : Nat) : Int)
  · have hcond := hV_iff.mpr hnoov
    simp only [hcond, ↓reduceIte]
    have hsub_exact : (x - y).toInt = x.toInt - y.toInt := by
      rw [hsub_toInt, hpow_nat]
      exact int_bmod_eq_self_of_range htwo_pos hnoov.1 hnoov.2
    rcases hN_val (lsb (x - y) (n - 1)) with hN0 | hN1
    · rw [hN0]; simp only [true_iff]
      have hnotneg : ¬ ((x - y).toInt < 0) := by
        intro hlt; have := hN_iff.mpr hlt; rw [hN0] at this; exact absurd this (by decide)
      omega
    · rw [hN1]
      have hneg : (x - y).toInt < 0 := hN_iff.mp hN1
      constructor
      · intro hc; exact absurd hc (by decide)
      · intro hle; omega
  · have hcond : ¬ (BitVec.signExtend (n + 1) (x - y) =
        BitVec.signExtend (n + 1) x + BitVec.signExtend (n + 1) (~~~y) +
          BitVec.zeroExtend (n + 1) 1#1) := fun h => hnoov (hV_iff.mp h)
    simp only [hcond, ↓reduceIte]
    rw [hN_iff]
    by_cases hpos : ((2 ^ (n - 1) : Nat) : Int) ≤ x.toInt - y.toInt
    · have hsub_neg : (x - y).toInt = x.toInt - y.toInt - ((2 ^ n : Nat) : Int) := by
        rw [hsub_toInt, Int.bmod_def]
        have hmod : (x.toInt - y.toInt) % ((2 ^ n : Nat) : Int) = x.toInt - y.toInt :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]
        have hhalf : (((2 ^ n : Nat) : Int) + 1) / 2 = ((2 ^ (n - 1) : Nat) : Int) := by omega
        rw [hhalf]
        have hnotlt : ¬ (x.toInt - y.toInt < ((2 ^ (n - 1) : Nat) : Int)) := by omega
        simp only [hnotlt, ↓reduceIte]
      have hneg : (x - y).toInt < 0 := by omega
      have hle : y.toInt ≤ x.toInt := by omega
      simp only [hneg, hle]
    · have hsub_pos : (x - y).toInt = x.toInt - y.toInt + ((2 ^ n : Nat) : Int) := by
        rw [hsub_toInt, Int.bmod_def]
        have hmod : (x.toInt - y.toInt) % ((2 ^ n : Nat) : Int) =
            x.toInt - y.toInt + ((2 ^ n : Nat) : Int) := by
          have h1 : (x.toInt - y.toInt + ((2 ^ n : Nat) : Int)) % ((2 ^ n : Nat) : Int) =
              x.toInt - y.toInt + ((2 ^ n : Nat) : Int) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rwa [Int.add_emod_right] at h1
        rw [hmod]
        have hhalf : (((2 ^ n : Nat) : Int) + 1) / 2 = ((2 ^ (n - 1) : Nat) : Int) := by omega
        rw [hhalf]
        have hlt_half : x.toInt - y.toInt + ((2 ^ n : Nat) : Int) < ((2 ^ (n - 1) : Nat) : Int) := by omega
        simp only [hlt_half, ↓reduceIte]
      have hnotneg : ¬ ((x - y).toInt < 0) := by omega
      have hnotle : ¬ (y.toInt ≤ x.toInt) := by omega
      simp only [hnotneg, hnotle]

/-- Pure-kernel unsigned `>` (`HI`: `C = 1 ∧ Z = 0`) for `SUBS`/`CMP`. -/
theorem addWithCarry_sub_hi_iff {n : Nat} (x y : BitVec n) :
    ((AddWithCarry x (~~~y) 1#1).snd.c = 1#1 ∧ (AddWithCarry x (~~~y) 1#1).snd.z = 0#1) ↔
    BitVec.ult y x := by
  have hc := addWithCarry_sub_c_iff x y
  have hz := addWithCarry_sub_z_iff x y
  have hz0 : (AddWithCarry x (~~~y) 1#1).snd.z = 0#1 ↔ x ≠ y := by
    constructor
    · intro h0 hxy
      have h1 := hz.mpr hxy
      rw [h0] at h1; exact absurd h1 (by decide)
    · intro hne
      have h := (AddWithCarry x (~~~y) 1#1).snd.z.isLt
      rcases (show (AddWithCarry x (~~~y) 1#1).snd.z.toNat = 0 ∨
                   (AddWithCarry x (~~~y) 1#1).snd.z.toNat = 1 by omega) with h0 | h1
      · exact BitVec.eq_of_toNat_eq (by simp [h0])
      · exfalso; exact hne (hz.mp (BitVec.eq_of_toNat_eq (by simp [h1])))
  rw [hc, hz0, BitVec.ult, decide_eq_true_eq, BitVec.le_def]
  constructor
  · rintro ⟨hle, hne⟩
    have : y.toNat ≠ x.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq.symm)
    omega
  · intro hlt
    exact ⟨by omega, fun heq => by rw [heq] at hlt; omega⟩

/-- Pure-kernel signed `>` (`GT`: `N = V ∧ Z = 0`) for `SUBS`/`CMP`. -/
theorem addWithCarry_sub_gt_iff {n : Nat} (hn : 1 ≤ n) (x y : BitVec n) :
    ((AddWithCarry x (~~~y) 1#1).snd.n = (AddWithCarry x (~~~y) 1#1).snd.v ∧
     (AddWithCarry x (~~~y) 1#1).snd.z = 0#1) ↔
    BitVec.slt y x := by
  have hnv := addWithCarry_sub_n_eq_v_iff hn x y
  have hz := addWithCarry_sub_z_iff x y
  have hz0 : (AddWithCarry x (~~~y) 1#1).snd.z = 0#1 ↔ x ≠ y := by
    constructor
    · intro h0 hxy
      have h1 := hz.mpr hxy
      rw [h0] at h1; exact absurd h1 (by decide)
    · intro hne
      have h := (AddWithCarry x (~~~y) 1#1).snd.z.isLt
      rcases (show (AddWithCarry x (~~~y) 1#1).snd.z.toNat = 0 ∨
                   (AddWithCarry x (~~~y) 1#1).snd.z.toNat = 1 by omega) with h0 | h1
      · exact BitVec.eq_of_toNat_eq (by simp [h0])
      · exfalso; exact hne (hz.mp (BitVec.eq_of_toNat_eq (by simp [h1])))
  rw [hnv, hz0, BitVec.slt, BitVec.sle, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hne⟩
    have : y.toInt ≠ x.toInt := fun heq => hne (BitVec.toInt_inj.mp heq.symm)
    omega
  · intro hlt
    exact ⟨by omega, fun heq => by rw [heq] at hlt; omega⟩

/-- Pure-kernel `Z` flag characterization of `ANDS`/`TST` (`zero_flag_spec`). -/
theorem zero_flag_spec_eq_one_iff {n : Nat} (bv : BitVec n) :
    zero_flag_spec bv = 1#1 ↔ bv = 0#n := by
  unfold zero_flag_spec
  by_cases h : bv = BitVec.zero n
  · simp [h, BitVec.zero_eq]
  · simp only [h, ↓reduceIte]
    constructor
    · intro hc; exact absurd hc (by decide)
    · intro h0; exact absurd h0 h

end LnsymPureLemmas

/-! ## 6. `MetaM` `StateField` Non-Interference & Symbolic Stepper Tactics -/

section StateStepperTactics

/-- Collect all `(fld1, fld2)` pairs appearing in `r fld1 (w fld2 v s)` inside `e`,
plus all `idx` appearing in `read_gpr_zr _ idx _` or `write_gpr_zr _ idx _ _`. -/
private partial def collectStateFieldPairs (e : Expr)
    (acc : Array (Expr × Expr)) (zrRegs : Array Expr) :
    MetaM (Array (Expr × Expr) × Array Expr) := do
  let mut pairs := acc
  let mut zrs := zrRegs
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``r && args.size == 2 then
      let fld1 := args[0]!
      let st := args[1]!
      if st.isAppOfArity ``w 3 then
        let fld2 := st.getAppArgs[0]!
        pairs := pairs.push (fld1, fld2)
    else if (fn.isConstOf ``read_gpr_zr && args.size == 3) then
      zrs := zrs.push args[1]!
    else if (fn.isConstOf ``write_gpr_zr && args.size == 4) then
      zrs := zrs.push args[1]!
    for a in args do
      let (p', z') ← collectStateFieldPairs a pairs zrs
      pairs := p'
      zrs := z'
  | .lam _ t b _ =>
    let (p1, z1) ← collectStateFieldPairs t pairs zrs
    let (p2, z2) ← collectStateFieldPairs b p1 z1
    pairs := p2; zrs := z2
  | .forallE _ t b _ =>
    let (p1, z1) ← collectStateFieldPairs t pairs zrs
    let (p2, z2) ← collectStateFieldPairs b p1 z1
    pairs := p2; zrs := z2
  | .letE _ t v b _ =>
    let (p1, z1) ← collectStateFieldPairs t pairs zrs
    let (p2, z2) ← collectStateFieldPairs v p1 z1
    let (p3, z3) ← collectStateFieldPairs b p2 z2
    pairs := p3; zrs := z3
  | .mdata _ b | .proj _ _ b =>
    let (p1, z1) ← collectStateFieldPairs b pairs zrs
    pairs := p1; zrs := z1
  | _ => pure ()
  return (pairs, zrs)

/-- Try to synthesize a kernel proof of `a ≠ b` for `BitVec 5` or `StateField`
from local hypotheses, constructor disjointness, or closed decidable evaluation. -/
private partial def tryProveNe (a b : Expr) : MetaM (Option Expr) := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if ← isDefEq a b then return none
  -- Check local context directly for `a ≠ b` or `b ≠ a`
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let hty ← instantiateMVars ldecl.type
    if let some neg := hty.not? then
      if let some (_, x, y) := neg.eq? then
        if (← isDefEq x a) && (← isDefEq y b) then
          return some ldecl.toExpr
        if (← isDefEq x b) && (← isDefEq y a) then
          return some (← mkAppM ``Ne.symm #[ldecl.toExpr])
  -- If `a = StateField.GPR i` and `b = StateField.GPR j`, lift `i ≠ j`!
  if a.isAppOfArity ``StateField.GPR 1 && b.isAppOfArity ``StateField.GPR 1 then
    if let some hRegNe ← tryProveNe a.appArg! b.appArg! then
      let eqTy ← mkEq a b
      let pf ← withLocalDeclD `h eqTy fun h => do
        let hInj ← mkAppM ``StateField.GPR.inj #[h]
        mkLambdaFVars #[h] (mkApp hRegNe hInj)
      return some pf
  -- Closed concrete decidable inequality (e.g. `16#5 ≠ 31#5`, `StateField.PC ≠ StateField.ERR`)
  if !a.hasFVar && !b.hasFVar && !a.hasMVar && !b.hasMVar then
    let neProp ← mkAppM ``Ne #[a, b]
    if let some pf ← mkKernelDecideTrue neProp then
      return some pf
  -- Distinct `StateField` constructors with symbolic payloads (e.g. `GPR r ≠ PC`)
  let fnA := a.getAppFn
  let fnB := b.getAppFn
  if fnA.isConst && fnB.isConst && fnA.constName! != fnB.constName! then
    if (← isInductive ``StateField) then
      let eqTy ← mkEq a b
      let pf? ← try
        let pf ← withLocalDeclD `h eqTy fun h => do
          let noConf ← mkAppM ``StateField.noConfusion #[mkConst ``False, h]
          mkLambdaFVars #[h] noConf
        pure (some pf)
      catch _ => pure none
      if pf?.isSome then return pf?
  return none

/-- `trjitt_lnsym_state_frame`: `MetaM` tactic that resolves `r fld1 (w fld2 v s)` chains
and `read_gpr_zr`/`write_gpr_zr` (`reg ≠ 31#5`) guards using pure-kernel proofs. -/
def runTrjittLnsymStateFrame : TacticM Unit := do
  -- First expose `r`/`w` by unfolding accessor wrappers
  evalTactic (← `(tactic|
    try simp only [trjitt_arm64_simp, trjitt_lnsym_simp]))
  if (← getUnsolvedGoals).isEmpty then return
  let mvarId ← getMainGoal
  mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    let (pairs, zrs) ← collectStateFieldPairs target #[] #[]
    let mut curMVar := mvarId
    let mut idx : Nat := 0
    for (fld1, fld2) in pairs do
      if let some pf ← curMVar.withContext (tryProveNe fld1 fld2) then
        let name := Name.mkSimple s!"_lnsym_ne_{idx}"
        idx := idx + 1
        let (_, nextMVar) ← curMVar.withContext do
          let pfTy ← inferType pf
          let m1 ← curMVar.assert name pfTy pf
          m1.intro1P
        curMVar := nextMVar
    let sp31 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit 31)
    for reg in zrs do
      if let some pf ← curMVar.withContext (tryProveNe reg sp31) then
        let name := Name.mkSimple s!"_lnsym_nzr_{idx}"
        idx := idx + 1
        let (_, nextMVar) ← curMVar.withContext do
          let pfTy ← inferType pf
          let m1 ← curMVar.assert name pfTy pf
          m1.intro1P
        curMVar := nextMVar
    replaceMainGoal [curMVar]
  evalTactic (← `(tactic|
    simp_all only [trjitt_arm64_simp, trjitt_lnsym_simp, not_true_eq_false, not_false_eq_true]))
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic| try rfl))

elab "trjitt_lnsym_state_frame" : tactic => runTrjittLnsymStateFrame

/-- `trjitt_lnsym_step`: symbolic single-step execution tactic for `LNSym` `stepi`.
Applies `stepi_eq_of_fetch_inst_of_decode_raw_inst` (unfolding `run (n+1) s` when present),
discharges `decode_raw_inst` via `trjitt_lnsym_decode` / `@[trjitt_lnsym_decode_simp]`,
unfolds `exec_inst` and the matched ARMv8-A instruction semantics, and normalizes
`ArmState` fields via `trjitt_lnsym_state_frame`. -/
elab "trjitt_lnsym_step" : tactic => do
  evalTactic (← `(tactic|
    (try rw [run_opener_general];
     try rw [stepi_eq_of_fetch_inst_of_decode_raw_inst];
     any_goals first
       | assumption
       | (simp only [trjitt_arm64_simp, trjitt_lnsym_simp]; assumption)
       | trjitt_lnsym_decode
       | rfl;
     simp only [
       exec_inst,
       DPI.exec_add_sub_imm, DPI.exec_move_wide_imm, DPI.exec_logical_imm,
       DPI.exec_bitfield, DPI.exec_pc_rel_addressing,
       DPR.exec_add_sub_shifted_reg, DPR.exec_logical_shifted_reg,
       DPR.exec_logical_shifted_reg_op, DPR.decode_op,
       DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
       DPR.exec_data_processing_three_source, DPR.exec_data_processing_madd,
       DPR.exec_data_processing_one_source, DPR.exec_data_processing_rev,
       DPR.exec_conditional_select,
       BR.exec_compare_branch, BR.Compare_branch_inst.condition_holds,
       BR.Compare_branch_inst.branch_taken_pc,
       BR.exec_uncond_branch_imm, BR.Uncond_branch_imm_inst.branch_taken_pc,
       BR.exec_uncond_branch_reg,
       BR.exec_cond_branch_imm, BR.Cond_branch_imm_inst.condition_holds,
       BR.Cond_branch_imm_inst.branch_taken_pc,
       BR.exec_hints,
       LDST.exec_reg_imm_unsigned_offset, LDST.exec_reg_imm_common,
       LDST.supported_reg_imm, LDST.reg_imm_constrain_unpredictable, LDST.reg_imm_operation,
       LDST.exec_reg_pair_pre_indexed, LDST.exec_reg_pair_post_indexed,
       LDST.exec_reg_pair_signed_offset, LDST.exec_reg_pair_common,
       LDST.reg_pair_constrain_unpredictable, LDST.reg_pair_operation,
       decode_shift, shift_reg, ldst_read, ldst_write,
       trjitt_arm64_simp, trjitt_lnsym_simp];
     try trjitt_lnsym_state_frame)))

/-- `trjitt_lnsym_run`: repeatedly advances `run k s` through `k` `LNSym` steps and
closes `run 0 s = s` with `run_opener_zero`. -/
elab "trjitt_lnsym_run" : tactic => do
  evalTactic (← `(tactic|
    (repeat (rw [run_opener_general]; trjitt_lnsym_step);
     try rw [run_opener_zero];
     try trjitt_lnsym_state_frame)))

end StateStepperTactics

end Trjitt.Tactics.LnsymSim
