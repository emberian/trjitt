import Lean

/-!
# Metaprogrammed Forward-Simulation & ISA Proof Automation (`Trjitt.Tactics.Core`)

Custom `Lean.Elab.Tactic` and `MetaM` proof automation for universal (`∀ prog`) JIT compiler
verification without `bv_decide`, `native_decide`, or `Lean.ofReduceBool`
(strictly `[propext, Classical.choice, Quot.sound]`).

Provides:
1. Extensible simp sets: `trjitt_reg_simp`, `trjitt_arm64_simp`, `trjitt_bitfield_simp`.
2. Pure-kernel 32-bit bitfield packing/extraction/masking normalization theorems.
3. `trjitt_reg_frame`: `MetaM` register-file frame & read-after-write / read-over-write solver
   that inspects the goal and local context for `Reg` (`BitVec 5`), `UInt8`, and `Nat`
   register comparisons and synthesizes kernel equality/inequality proofs automatically.
4. `trjitt_bitfield`: `Elab.Tactic` + custom `MetaM` bitfield proof-term synthesizer for
   universal 32-bit instruction word roundtrip proofs (`decode (encode insn) = some insn`).
5. `trjitt_ext_reg` & `trjitt_sim_step`: lightweight register-map and monadic step hooks.
-/

register_simp_attr trjitt_reg_simp
register_simp_attr trjitt_arm64_simp
register_simp_attr trjitt_bitfield_simp

namespace Trjitt.Tactics

open Lean Elab Tactic Meta

/-! ## 1. Pure-Kernel Bitfield Normalization Theorems (Zero `bv_decide`) -/

section BitfieldLemmas

theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

theorem bv_extractLsb'_or {w : Nat} (x y : BitVec w) (lo len : Nat) :
    (x ||| y).extractLsb' lo len = x.extractLsb' lo len ||| y.extractLsb' lo len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, hi]

theorem bv_extractLsb'_zero {w : Nat} (lo len : Nat) :
    (0#w).extractLsb' lo len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem bv_or_and {w : Nat} (x y m : BitVec w) :
    (x ||| y) &&& m = (x &&& m) ||| (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem bv_or_ushiftRight {w : Nat} (x y : BitVec w) (r : Nat) :
    (x ||| y) >>> r = (x >>> r) ||| (y >>> r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]

theorem bv_extractLsb'_setWidth_shiftLeft_disjoint {k : Nat} (v : BitVec k)
    (s lo len : Nat) (hdisj : lo + len ≤ s ∨ s + k ≤ lo) :
    ((v.setWidth 32) <<< s).extractLsb' lo len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  rcases hdisj with h1 | h2
  · have hlt : lo + i < s := by omega
    simp [hlt]
  · by_cases h32 : lo + i < 32
    · by_cases hs : lo + i < s
      · simp [h32, hs]
      · have hge : k ≤ lo + i - s := by omega
        have hv : v.getLsbD (lo + i - s) = false := bv_getLsbD_of_ge v hge
        simp [h32, hs, hv]
    · simp [h32]

theorem bv_extractLsb'_setWidth_disjoint {k : Nat} (v : BitVec k)
    (lo len : Nat) (hdisj : k ≤ lo) :
    (v.setWidth 32).extractLsb' lo len = 0#len := by
  have h := bv_extractLsb'_setWidth_shiftLeft_disjoint v 0 lo len (Or.inr (by omega))
  simpa using h

theorem bv_extractLsb'_setWidth_shiftLeft_exact {k : Nat} (v : BitVec k)
    (s : Nat) (hbound : s + k ≤ 32) :
    ((v.setWidth 32) <<< s).extractLsb' s k = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h32 : s + i < 32 := by omega
  have hlt : ¬ (s + i < s) := by omega
  have hsub : s + i - s = i := Nat.add_sub_cancel_left s i
  simp [hi, h32, hlt, hsub]

theorem bv_extractLsb'_setWidth_exact {k : Nat} (v : BitVec k) (hbound : k ≤ 32) :
    (v.setWidth 32).extractLsb' 0 k = v := by
  have h := bv_extractLsb'_setWidth_shiftLeft_exact v 0 (by omega)
  simpa using h

theorem bv_and_setWidth_shiftLeft_eq_zero {k : Nat} (v : BitVec k)
    (s : Nat) (m : BitVec 32) (hm : m.extractLsb' s k = 0#k) :
    ((v.setWidth 32) <<< s) &&& m = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases hlt : i < s
  · simp [hlt]
  · by_cases hge : k ≤ i - s
    · have hv : v.getLsbD (i - s) = false := bv_getLsbD_of_ge v hge
      simp [hlt, hv]
    · have hk : i - s < k := by omega
      have hmi : m.getLsbD i = false := by
        have heq := congrArg (fun b => b.getLsbD (i - s)) hm
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hk, decide_true,
                   Bool.true_and] at heq
        have hadd : s + (i - s) = i := by omega
        rwa [hadd] at heq
      simp [hlt, hmi]

theorem bv_and_setWidth_eq_zero {k : Nat} (v : BitVec k)
    (m : BitVec 32) (hm : m.extractLsb' 0 k = 0#k) :
    (v.setWidth 32) &&& m = 0#32 := by
  have h := bv_and_setWidth_shiftLeft_eq_zero v 0 m hm
  simpa using h

theorem bv_ushiftRight_setWidth_shiftLeft_eq_zero {k : Nat} (v : BitVec k)
    (s r : Nat) (h : s + k ≤ r) :
    ((v.setWidth 32) <<< s) >>> r = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases h32 : r + i < 32
  · have hns : ¬ (r + i < s) := by omega
    have hge : k ≤ r + i - s := by omega
    have hv : v.getLsbD (r + i - s) = false := bv_getLsbD_of_ge v hge
    simp [h32, hns, hv]
  · simp [h32]

theorem bv_ushiftRight_setWidth_eq_zero {k : Nat} (v : BitVec k)
    (r : Nat) (h : k ≤ r) :
    (v.setWidth 32) >>> r = 0#32 := by
  have h0 := bv_ushiftRight_setWidth_shiftLeft_eq_zero v 0 r (by omega)
  simpa using h0

/-- Lift `UInt32` left shift by `b` (`b.toNat < 32`) to `BitVec 32` Nat shift. -/
theorem u32_toBitVec_shiftLeft_lt (a b : UInt32) (hb : b.toNat < 32) :
    (a <<< b).toBitVec = a.toBitVec <<< b.toNat := by
  rw [UInt32.toBitVec_shiftLeft]
  have hmod : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt hb
  simp [hmod]

/-- Lift `UInt32` right shift by `b` (`b.toNat < 32`) to `BitVec 32` Nat shift. -/
theorem u32_toBitVec_shiftRight_lt (a b : UInt32) (hb : b.toNat < 32) :
    (a >>> b).toBitVec = a.toBitVec >>> b.toNat := by
  rw [UInt32.toBitVec_shiftRight]
  have hmod : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt hb
  simp [hmod]

theorem u16_toUInt32_toBitVec (x : UInt16) :
    x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x.toUInt32.toBitVec.toNat = x.toNat := by
    rw [UInt32.toNat_toBitVec, UInt16.toNat_toUInt32]
  have h2 : (x.toBitVec.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec]
    have hx : x.toNat < 2 ^ 16 := x.toBitVec.isLt
    exact Nat.mod_eq_of_lt (by omega)
  exact h1.trans h2.symm

theorem u8_toUInt32_toBitVec (x : UInt8) :
    x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x.toUInt32.toBitVec.toNat = x.toNat := by
    rw [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32]
  have h2 : (x.toBitVec.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    have hx : x.toNat < 2 ^ 8 := x.toBitVec.isLt
    exact Nat.mod_eq_of_lt (by omega)
  exact h1.trans h2.symm

theorem u32_toUInt8_toBitVec (x : UInt32) :
    x.toUInt8.toBitVec = x.toBitVec.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Pure-kernel 4-byte little-endian `UInt32` roundtrip lemma. -/
theorem u32_le_pack_unpack (w : UInt32) :
    (w &&& 0xFF).toUInt8.toUInt32 |||
    (((w >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
    (((w >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
    (((w >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      u32_toBitVec_shiftLeft_lt _ 8 (by decide),
      u32_toBitVec_shiftLeft_lt _ 16 (by decide),
      u32_toBitVec_shiftLeft_lt _ 24 (by decide),
      u8_toUInt32_toBitVec, u8_toUInt32_toBitVec, u8_toUInt32_toBitVec, u8_toUInt32_toBitVec,
      u32_toUInt8_toBitVec, u32_toUInt8_toBitVec, u32_toUInt8_toBitVec, u32_toUInt8_toBitVec,
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_and,
      u32_toBitVec_shiftRight_lt _ 8 (by decide),
      u32_toBitVec_shiftRight_lt _ 16 (by decide),
      u32_toBitVec_shiftRight_lt _ 24 (by decide)]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
             BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
             Nat.zero_add, hi, decide_true, Bool.true_and]
  have hmask : ∀ j, j < 8 → (255#32).getLsbD j = true := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    simp [h8, h16, h24, hmask i h8]
  · by_cases h16 : i < 16
    · have hi8 : i - 8 < 8 := by omega
      have hi8_32 : i - 8 < 32 := by omega
      have h24 : i < 24 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [h8, h16, h24, hi8, hi8_32, hmask (i - 8) hi8, hadd]
    · by_cases h24 : i < 24
      · have hi16 : i - 16 < 8 := by omega
        have hi16_32 : i - 16 < 32 := by omega
        have hadd : 16 + (i - 16) = i := by omega
        have hge8 : ¬ (i - 8 < 8) := by omega
        simp [h8, h16, h24, hi16, hi16_32, hge8, hmask (i - 16) hi16, hadd]
      · have hi24 : i - 24 < 8 := by omega
        have hi24_32 : i - 24 < 32 := by omega
        have hadd : 24 + (i - 24) = i := by omega
        have hge8 : ¬ (i - 8 < 8) := by omega
        have hge16 : ¬ (i - 16 < 8) := by omega
        simp [h8, h16, h24, hi24, hi24_32, hge8, hge16, hmask (i - 24) hi24, hadd]

end BitfieldLemmas

/-! ## 2. `MetaM` Register-File Frame & Update Solver (`trjitt_reg_frame`) -/

section RegFrameTactic

/-- Check whether a type expression denotes a register index (`BitVec 5`, `UInt8`, `Nat`, or any
`Reg` structure). -/
private def isRegLikeType (ty : Expr) : MetaM Bool := do
  let ty ← whnf ty
  if ty.isConstOf ``Nat || ty.isConstOf ``UInt8 then
    return true
  if ty.isAppOfArity ``BitVec 1 then
    return true
  let fn := ty.getAppFn
  if let .const nm _ := fn then
    let s := nm.toString
    if s.endsWith ".Reg" || s == "Reg" then
      return true
  return false

/-- Recursively collect register-typed `(lhs, rhs)` pairs occurring in `BEq.beq` or `Eq` terms. -/
private partial def collectRegPairs (e : Expr) (acc : Array (Expr × Expr × Expr)) :
    MetaM (Array (Expr × Expr × Expr)) := do
  let mut out := acc
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``BEq.beq && args.size == 4 then
      let ty := args[0]!
      if ← isRegLikeType ty then
        out := out.push (ty, args[2]!, args[3]!)
    else if fn.isConstOf ``Eq && args.size == 3 then
      let ty := args[0]!
      if ← isRegLikeType ty then
        out := out.push (ty, args[1]!, args[2]!)
    for a in args do
      out ← collectRegPairs a out
  | .lam _ t b _ =>
    out ← collectRegPairs t out
    out ← collectRegPairs b out
  | .forallE _ t b _ =>
    out ← collectRegPairs t out
    out ← collectRegPairs b out
  | .letE _ t v b _ =>
    out ← collectRegPairs t out
    out ← collectRegPairs v out
    out ← collectRegPairs b out
  | .mdata _ b =>
    out ← collectRegPairs b out
  | .proj _ _ b =>
    out ← collectRegPairs b out
  | _ => pure ()
  return out

/-- Try to synthesize a kernel proof of `lhs = rhs` or `lhs ≠ rhs` (without `native_decide`)
from definitional equality, closed concrete decidable evaluation, or existing local hypotheses. -/
private def tryProveRegRel (_ty lhs rhs : Expr) : MetaM (Option (Bool × Expr)) := do
  if ← isDefEq lhs rhs then
    let pf ← mkEqRefl lhs
    return some (true, pf)
  -- Check local context for `h : lhs = rhs`, `rhs = lhs`, `lhs ≠ rhs`, or `rhs ≠ lhs`.
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let hty ← instantiateMVars ldecl.type
    if let some (_, a, b) := hty.eq? then
      if (← isDefEq a lhs) && (← isDefEq b rhs) then
        return some (true, ldecl.toExpr)
      if (← isDefEq a rhs) && (← isDefEq b lhs) then
        return some (true, ← mkEqSymm ldecl.toExpr)
    else if let some neg := hty.not? then
      if let some (_, a, b) := neg.eq? then
        if (← isDefEq a lhs) && (← isDefEq b rhs) then
          return some (false, ldecl.toExpr)
        if (← isDefEq a rhs) && (← isDefEq b lhs) then
          let neSymm ← mkAppM ``Ne.symm #[ldecl.toExpr]
          return some (false, neSymm)
  -- For closed concrete register expressions, synthesize a pure-kernel `Decidable` proof.
  let lhs' ← instantiateMVars lhs
  let rhs' ← instantiateMVars rhs
  if !lhs'.hasFVar && !rhs'.hasFVar && !lhs'.hasMVar && !rhs'.hasMVar then
    let eqProp ← mkEq lhs' rhs'
    if let some decInst ← synthInstance? (← mkAppM ``Decidable #[eqProp]) then
      let decExpr ← mkAppOptM ``Decidable.decide #[eqProp, decInst]
      let reduced ← whnf decExpr
      if reduced.isConstOf ``Bool.true then
        let rflPf ← mkEqRefl (mkConst ``Bool.true)
        let pf ← mkAppOptM ``of_decide_eq_true #[eqProp, decInst, rflPf]
        return some (true, pf)
      else if reduced.isConstOf ``Bool.false then
        let rflPf ← mkEqRefl (mkConst ``Bool.false)
        let pf ← mkAppOptM ``of_decide_eq_false #[eqProp, decInst, rflPf]
        return some (false, pf)
  return none

/-- Run `trjitt_reg_frame`: inspects the goal and local context for functional register updates,
`Array.set` / `Array.set!` / `getReg` / `setReg` chains, and concrete/hypothesized register
equalities/inequalities, synthesizing kernel proofs and simplifying them away. -/
def runTrjittRegFrame : TacticM Unit := do
  -- First unfold `@[trjitt_reg_simp]` register accessor/update lemmas so comparisons are exposed.
  evalTactic (← `(tactic|
    try simp only [trjitt_reg_simp, beq_self_eq_true, ite_true, ite_false, cond_true, cond_false]))
  if (← getUnsolvedGoals).isEmpty then return
  -- Inspect the resulting target for register comparisons and materialize kernel proofs into context.
  let mvarId ← getMainGoal
  mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    let pairs ← collectRegPairs target #[]
    let mut curMVar := mvarId
    let mut idx : Nat := 0
    for (ty, lhs, rhs) in pairs do
      if let some (isEq, pf) ← curMVar.withContext (tryProveRegRel ty lhs rhs) then
        let name := Name.mkSimple s!"_trjitt_rf_{idx}"
        idx := idx + 1
        let (fvarId, nextMVar) ← curMVar.withContext do
          let pfTy ← inferType pf
          let m1 ← curMVar.assert name pfTy pf
          m1.intro1P
        let _ := fvarId
        curMVar := nextMVar
        -- If we proved `lhs ≠ rhs`, also materialize `(lhs == rhs) = false` when `LawfulBEq` exists.
        if !isEq then
          let optBeq ← curMVar.withContext do
            try
              let beqFalse ← mkAppM ``beq_eq_false_iff_ne #[]
              let _ := beqFalse
              let pfFalse ← mkAppM ``bne_iff_ne #[]
              let _ := pfFalse
              let hBeq ← mkAppM ``beq_false_of_ne #[pf]
              return some hBeq
            catch _ => return none
          if let some hBeq := optBeq then
            let bname := Name.mkSimple s!"_trjitt_rfb_{idx}"
            idx := idx + 1
            let (_, nextMVar2) ← curMVar.withContext do
              let hTy ← inferType hBeq
              let m1 ← curMVar.assert bname hTy hBeq
              m1.intro1P
            curMVar := nextMVar2
    replaceMainGoal [curMVar]
  -- Now simplify using the materialized kernel register facts + `trjitt_reg_simp`.
  evalTactic (← `(tactic|
    simp_all only [trjitt_reg_simp,
      beq_self_eq_true, beq_iff_eq, bne_iff_ne,
      ite_true, ite_false, cond_true, cond_false,
      Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true,
      Array.getElem_set_self, Array.getElem_set_ne, Array.size_set]))
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic| try rfl))

/-- `trjitt_reg_frame`: `Lean.Elab.Tactic` metaprogrammed register-file frame and
read-after-write / read-over-write solver across `Reg` (`BitVec 5`), guest `r0..r10` (`UInt8`),
and functional register maps. -/
elab "trjitt_reg_frame" : tactic => runTrjittRegFrame

/-- `trjitt_ext_reg`: discharges functional register-map update non-interference goals of the form
`(fun r' => if r' == dst then v else regs r') r = ...` by splitting decidable register equalities
and normalizing booleans in the kernel. -/
elab "trjitt_ext_reg" : tactic => do
  evalTactic (← `(tactic|
    repeat (first
      | rfl
      | simp only [beq_self_eq_true, cond_true, ite_true, Bool.true_eq_false, reduceCtorEq]
      | split <;> simp_all)))

/-- `trjitt_sim_step`: single-step symbolic machine-state evaluator hook (extended by `Trjitt.Tactics.IsaSim`
for compositional multi-instruction AArch64 and x86-64 templates). -/
macro "trjitt_sim_step" : tactic =>
  `(tactic| (simp only [bind, Option.bind, pure]; try trjitt_reg_frame))

end RegFrameTactic

/-! ## 3. `MetaM` 32-bit Bitfield Roundtrip Automation (`trjitt_bitfield`) -/

section BitfieldTactic

/-- Helper: extract a concrete `Nat` literal from an `Expr` (handling `OfNat.ofNat`, `Nat.lit`, etc.). -/
private def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  if let some n ← getNatValue? e then
    return some n
  if let some n ← (evalNat e).run then
    return some n
  let e' ← whnf e
  if let some n ← getNatValue? e' then
    return some n
  return none

/-- Helper: extract a concrete `UInt32` value `< 2^32` from a closed `UInt32` literal expression. -/
private def getU32NatLit? (e : Expr) : MetaM (Option Nat) := do
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n ← getNatLit? e.getAppArgs[1]! then
      return some (n % 2 ^ 32)
  if e.isAppOfArity ``UInt32.ofNat 1 then
    if let some n ← getNatLit? e.getAppArgs[0]! then
      return some (n % 2 ^ 32)
  let bNat ← mkAppM ``UInt32.toNat #[e]
  getNatLit? bNat

/-- Check whether an expression is `BitVec.setWidth 32 v` or `BitVec.zeroExtend 32 v`,
returning `(kExpr, vExpr)` where `v : BitVec k`. -/
private def matchExtend32? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.zeroExtend 3 then
    let args := e.getAppArgs
    some (args[0]!, args[2]!)
  else
    none

theorem bv_zeroExtend_eq_setWidth {k : Nat} (n : Nat) (v : BitVec k) :
    v.zeroExtend n = v.setWidth n := rfl

/-- Build a pure-kernel proof of a closed decidable proposition using `of_decide_eq_true`
under full definitional reduction (zero `native_decide`). -/
private def mkKernelDecideTrue (prop : Expr) : MetaM (Option Expr) := do
  let some decInst ← synthInstance? (← mkAppM ``Decidable #[prop]) | return none
  withTransparency .all do
    let dec ← mkAppOptM ``Decidable.decide #[prop, decInst]
    if ← isDefEq dec (mkConst ``Bool.true) then
      let pf ← mkAppOptM ``of_decide_eq_true #[prop, decInst, ← mkEqRefl (mkConst ``Bool.true)]
      return some pf
    return none

/-- Custom `simproc` for `((v.setWidth 32) <<< s).extractLsb' lo len`:
automatically discharges disjoint slices to `0#len`, exact slices to `v`, and constant slices
to `0#len` via pure kernel terms. -/
simproc_decl trjittExtractShiftSimproc (BitVec.extractLsb' _ _ _) := fun e => do
  let args := e.getAppArgs
  if args.size != 4 then return .continue
  let wExpr := args[0]!
  let loExpr := args[1]!
  let lenExpr := args[2]!
  let xExpr := args[3]!
  if (← getNatLit? wExpr) != some 32 then return .continue
  let some lo ← getNatLit? loExpr | return .continue
  let some len ← getNatLit? lenExpr | return .continue
  -- Case 1: `(x ||| y).extractLsb' lo len` -> distribute
  if xExpr.isAppOfArity ``HOr.hOr 6 then
    let xArgs := xExpr.getAppArgs
    let pf ← mkAppM ``bv_extractLsb'_or #[xArgs[4]!, xArgs[5]!, loExpr, lenExpr]
    let rhs ← mkAppM ``HOr.hOr #[
      ← mkAppM ``BitVec.extractLsb' #[loExpr, lenExpr, xArgs[4]!],
      ← mkAppM ``BitVec.extractLsb' #[loExpr, lenExpr, xArgs[5]!]]
    return .visit { expr := rhs, proof? := some pf }
  -- Case 2: `((v.setWidth 32) <<< s).extractLsb' lo len`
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
          let pf ← mkAppOptM ``bv_extractLsb'_setWidth_shiftLeft_disjoint
            #[kExpr, vExpr, shiftExpr, loExpr, lenExpr, disjPf]
          let zeroRhs ← mkAppM ``BitVec.ofNat #[lenExpr, mkNatLit 0]
          return .done { expr := zeroRhs, proof? := some pf }
        else if lo == s && len == k && s + k ≤ 32 then
          let bndProp ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[shiftExpr, kExpr], mkNatLit 32]
          let some bndPf ← mkKernelDecideTrue bndProp | return .continue
          let pf ← mkAppOptM ``bv_extractLsb'_setWidth_shiftLeft_exact
            #[kExpr, vExpr, shiftExpr, bndPf]
          return .done { expr := vExpr, proof? := some pf }
  -- Case 3: `(v.setWidth 32).extractLsb' lo len` (unshifted field)
  if let some (kExpr, vExpr) := matchExtend32? xExpr then
    if let some k ← getNatLit? kExpr then
      if k ≤ lo then
        let leProp ← mkAppM ``LE.le #[kExpr, loExpr]
        let some lePf ← mkKernelDecideTrue leProp | return .continue
        let pf ← mkAppOptM ``bv_extractLsb'_setWidth_disjoint
          #[kExpr, vExpr, loExpr, lenExpr, lePf]
        let zeroRhs ← mkAppM ``BitVec.ofNat #[lenExpr, mkNatLit 0]
        return .done { expr := zeroRhs, proof? := some pf }
      else if lo == 0 && len == k && k ≤ 32 then
        let bndProp ← mkAppM ``LE.le #[kExpr, mkNatLit 32]
        let some bndPf ← mkKernelDecideTrue bndProp | return .continue
        let pf ← mkAppOptM ``bv_extractLsb'_setWidth_exact #[kExpr, vExpr, bndPf]
        return .done { expr := vExpr, proof? := some pf }
  -- Case 4: Closed constant slice equal to `0#len`
  if !xExpr.hasFVar && !xExpr.hasMVar then
    let zeroRhs ← mkAppM ``BitVec.ofNat #[lenExpr, mkNatLit 0]
    if ← withTransparency .all (isDefEq e zeroRhs) then
      let pf ← withTransparency .all (mkEqRefl zeroRhs)
      return .done { expr := zeroRhs, proof? := some pf }
  return .continue

/-- Custom `simproc` for `((v.setWidth 32) <<< s) &&& mask`:
annihilates variable fields whenever `mask.extractLsb' s k = 0#k` (checked in kernel by `rfl`). -/
simproc_decl trjittAndMaskSimproc ((_ : BitVec 32) &&& (_ : BitVec 32)) := fun e => do
  let args := e.getAppArgs
  if args.size != 6 then return .continue
  let xExpr := args[4]!
  let mExpr := args[5]!
  if mExpr.hasFVar || mExpr.hasMVar then return .continue
  -- Distribute over `|||`
  if xExpr.isAppOfArity ``HOr.hOr 6 then
    let xArgs := xExpr.getAppArgs
    let pf ← mkAppM ``bv_or_and #[xArgs[4]!, xArgs[5]!, mExpr]
    let rhs ← mkAppM ``HOr.hOr #[
      ← mkAppM ``HAnd.hAnd #[xArgs[4]!, mExpr],
      ← mkAppM ``HAnd.hAnd #[xArgs[5]!, mExpr]]
    return .visit { expr := rhs, proof? := some pf }
  -- Shifted field `((v.setWidth 32) <<< s) &&& m`
  if xExpr.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    let sArgs := xExpr.getAppArgs
    let inner := sArgs[4]!
    let shiftExpr := sArgs[5]!
    if let some (kExpr, vExpr) := matchExtend32? inner then
      if let (some _, some _) := (← getNatLit? kExpr, ← getNatLit? shiftExpr) then
        let ext ← mkAppM ``BitVec.extractLsb' #[shiftExpr, kExpr, mExpr]
        let zeroK ← mkAppM ``BitVec.ofNat #[kExpr, mkNatLit 0]
        if ← withTransparency .all (isDefEq ext zeroK) then
          let pf ← withTransparency .all do
            mkAppOptM ``bv_and_setWidth_shiftLeft_eq_zero
              #[kExpr, vExpr, shiftExpr, mExpr, ← mkEqRefl zeroK]
          let zero32 ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 0]
          return .done { expr := zero32, proof? := some pf }
  -- Unshifted field `(v.setWidth 32) &&& m`
  if let some (kExpr, vExpr) := matchExtend32? xExpr then
    if let some _ ← getNatLit? kExpr then
      let ext ← mkAppM ``BitVec.extractLsb' #[mkNatLit 0, kExpr, mExpr]
      let zeroK ← mkAppM ``BitVec.ofNat #[kExpr, mkNatLit 0]
      if ← withTransparency .all (isDefEq ext zeroK) then
        let pf ← withTransparency .all do
          mkAppOptM ``bv_and_setWidth_eq_zero
            #[kExpr, vExpr, mExpr, ← mkEqRefl zeroK]
        let zero32 ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 0]
        return .done { expr := zero32, proof? := some pf }
  return .continue

/-- Custom `simproc` for `((v.setWidth 32) <<< s) >>> r`:
annihilates variable fields whenever `s + k ≤ r`. -/
simproc_decl trjittUshrSimproc ((_ : BitVec 32) >>> (_ : Nat)) := fun e => do
  let args := e.getAppArgs
  if args.size != 6 then return .continue
  let xExpr := args[4]!
  let rExpr := args[5]!
  let some r ← getNatLit? rExpr | return .continue
  -- Distribute over `|||`
  if xExpr.isAppOfArity ``HOr.hOr 6 then
    let xArgs := xExpr.getAppArgs
    let pf ← mkAppM ``bv_or_ushiftRight #[xArgs[4]!, xArgs[5]!, rExpr]
    let rhs ← mkAppM ``HOr.hOr #[
      ← mkAppM ``HShiftRight.hShiftRight #[xArgs[4]!, rExpr],
      ← mkAppM ``HShiftRight.hShiftRight #[xArgs[5]!, rExpr]]
    return .visit { expr := rhs, proof? := some pf }
  -- Shifted field `((v.setWidth 32) <<< s) >>> r`
  if xExpr.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    let sArgs := xExpr.getAppArgs
    let inner := sArgs[4]!
    let shiftExpr := sArgs[5]!
    if let some (kExpr, vExpr) := matchExtend32? inner then
      if let (some k, some s) := (← getNatLit? kExpr, ← getNatLit? shiftExpr) then
        if s + k ≤ r then
          let leProp ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[shiftExpr, kExpr], rExpr]
          let some lePf ← mkKernelDecideTrue leProp | return .continue
          let pf ← mkAppOptM ``bv_ushiftRight_setWidth_shiftLeft_eq_zero
            #[kExpr, vExpr, shiftExpr, rExpr, lePf]
          let zero32 ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 0]
          return .done { expr := zero32, proof? := some pf }
  -- Unshifted field `(v.setWidth 32) >>> r`
  if let some (kExpr, vExpr) := matchExtend32? xExpr then
    if let some k ← getNatLit? kExpr then
      if k ≤ r then
        let leProp ← mkAppM ``LE.le #[kExpr, rExpr]
        let some lePf ← mkKernelDecideTrue leProp | return .continue
        let pf ← mkAppOptM ``bv_ushiftRight_setWidth_eq_zero #[kExpr, vExpr, rExpr, lePf]
        let zero32 ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 0]
        return .done { expr := zero32, proof? := some pf }
  return .continue

/-- Custom `simproc` lifting `(a <<< b).toBitVec` (for concrete `b < 32`) into `a.toBitVec <<< b.toNat`. -/
simproc_decl trjittU32ShlSimproc (UInt32.toBitVec ((_ : UInt32) <<< (_ : UInt32))) := fun e => do
  let args := e.getAppArgs
  if args.size != 1 then return .continue
  let shl := args[0]!
  if !shl.isAppOfArity ``HShiftLeft.hShiftLeft 6 then return .continue
  let sArgs := shl.getAppArgs
  let aExpr := sArgs[4]!
  let bExpr := sArgs[5]!
  if bExpr.hasFVar || bExpr.hasMVar then return .continue
  let some k ← getU32NatLit? bExpr | return .continue
  if k < 32 then
    let bNat ← mkAppM ``UInt32.toNat #[bExpr]
    let ltProp ← mkAppM ``LT.lt #[bNat, mkNatLit 32]
    let some ltPf ← mkKernelDecideTrue ltProp | return .continue
    let pf ← mkAppM ``u32_toBitVec_shiftLeft_lt #[aExpr, bExpr, ltPf]
    let rhs ← mkAppM ``HShiftLeft.hShiftLeft #[← mkAppM ``UInt32.toBitVec #[aExpr], mkNatLit k]
    return .visit { expr := rhs, proof? := some pf }
  return .continue

/-- Custom `simproc` lifting `(a >>> b).toBitVec` (for concrete `b < 32`) into `a.toBitVec >>> b.toNat`. -/
simproc_decl trjittU32ShrSimproc (UInt32.toBitVec ((_ : UInt32) >>> (_ : UInt32))) := fun e => do
  let args := e.getAppArgs
  if args.size != 1 then return .continue
  let shr := args[0]!
  if !shr.isAppOfArity ``HShiftRight.hShiftRight 6 then return .continue
  let sArgs := shr.getAppArgs
  let aExpr := sArgs[4]!
  let bExpr := sArgs[5]!
  if bExpr.hasFVar || bExpr.hasMVar then return .continue
  let some k ← getU32NatLit? bExpr | return .continue
  if k < 32 then
    let bNat ← mkAppM ``UInt32.toNat #[bExpr]
    let ltProp ← mkAppM ``LT.lt #[bNat, mkNatLit 32]
    let some ltPf ← mkKernelDecideTrue ltProp | return .continue
    let pf ← mkAppM ``u32_toBitVec_shiftRight_lt #[aExpr, bExpr, ltPf]
    let rhs ← mkAppM ``HShiftRight.hShiftRight #[← mkAppM ``UInt32.toBitVec #[aExpr], mkNatLit k]
    return .visit { expr := rhs, proof? := some pf }
  return .continue

/-- `trjitt_bitfield`: pure-kernel bitfield packing/unpacking normalizer powered by custom
`MetaM` `simproc`s (`trjittExtractShiftSimproc`, `trjittAndMaskSimproc`, `trjittUshrSimproc`,
`trjittU32ShlSimproc`, `trjittU32ShrSimproc`).
Discharges `UInt32`/`BitVec 32` shift, mask, and `extractLsb'` roundtrips without `bv_decide`. -/
elab "trjitt_bitfield" : tactic => do
  evalTactic (← `(tactic|
    simp only [
      trjitt_bitfield_simp,
      bv_zeroExtend_eq_setWidth,
      UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_ofBitVec,
      u16_toUInt32_toBitVec, u8_toUInt32_toBitVec,
      trjittU32ShlSimproc, trjittU32ShrSimproc,
      bv_extractLsb'_or, bv_or_and, bv_or_ushiftRight,
      trjittExtractShiftSimproc, trjittAndMaskSimproc, trjittUshrSimproc,
      BitVec.zero_or, BitVec.or_zero, BitVec.zero_and, BitVec.and_zero,
      UInt16.ofBitVec_toBitVec, UInt32.ofBitVec_toBitVec,
      beq_self_eq_true, ite_true, ite_false]))
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic| try rfl))

end BitfieldTactic

end Trjitt.Tactics

