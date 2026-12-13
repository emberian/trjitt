/-
  Trjitt.Lcnf.ReflectDef
  Stage-0 Elaboration-Time Lean 4 Function Reflector (`#trjitt_reflect_def`).

  Closes the Stage-0 gap between real Lean 4 definitions (kernel `ConstantInfo.defnInfo`)
  and Quantitative `SolanaM` LCNF (`Trjitt.Lcnf.LcnfFun`) WITHOUT trusting the metaprogram:

  1. `#trjitt_reflect_def <leanFnIdent> as <targetLcnfName>` inspects the kernel environment
     (`(← getEnv).find? fnName`), extracts `ConstantInfo.defnInfo`, and recursively reflects
     real Lean 4 `Expr` combinators:
       - `UInt64` literals & `+`, `-`, `*`, `&&&`, `|||`, `^^^`, `<<<`, `>>>`
       - Comparisons `==`, `!=`, `<`, `≤`, `>`, `≥` (both `Bool` and `Prop`-valued)
       - `let` bindings (computational `UInt64`/`Bool` and erased `Prop` let-bindings)
       - `ite` / `dite` / `cond` (in tail position via `ifCond`, and non-tail via `jpDecl`!)
       - Linear `GuestMem.load` and `GuestMem.store` (via `match` or `Option` `do`/`bind`)
       - Erased `Sort 0` `Prop` hypotheses `(h : P) → ...` (mapped to `LcnfQty.zero`!)
     into a concrete `def <targetLcnfName> : Trjitt.Lcnf.LcnfFun`.
  2. Automatically elaborates and **kernel-typechecks** three theorems for every reflected def:
       - `<targetLcnfName>_qtt_linear`: `checkQttLinearFun <targetLcnfName> = true`
       - `<targetLcnfName>_eq_lean_def`: universal soundness bridge proving for ALL arguments,
         ALL `Prop` hypotheses, ALL initial `GuestMem`, and ALL `fuel ≥ <minFuel>` that
         `evalLcnfFun fuel <targetLcnfName> [args...] mem` matches `<leanFnIdent> args...`!
       - `<targetLcnfName>_erased_and_imp_eq_lean_def`: full composition with
         `lcnf_zero_erasure_fun_sound` and `checkLinearToken_fun_sound_default`, proving
         BOTH `Prop`-erased execution AND single-threaded in-place `GuestMem` execution
         match the original Lean 4 definition!
  3. Zero trusted reflection code: the elaborator is purely a proof-producing front-end;
     the Lean 4 kernel independently verifies every generated theorem, gated by
     `#trjitt_verify_axioms` (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

import Lean
import Trjitt.Lcnf.LinearCheck
import Trjitt.AxiomGate

namespace Trjitt.Lcnf.ReflectDef

open Lean Meta Elab Command
open Trjitt.Sbpf Trjitt.Lcnf

/-! ### 1. Return-Type Outcome Adapters & Kernel-Checked Bridge Lemmas -/

/-- Lift a pure failable `Option UInt64` Lean contract into `LcnfOutcome`, mapping `none`
    to early abort `.abort errCode mem` while preserving `mem` untouched. -/
def optionU64ToLcnfOutcome (errCode : UInt64) (mem : GuestMem) : Option UInt64 → LcnfOutcome
  | some v => .ok v mem
  | none   => .abort errCode mem

/-- Lift a stateful `Option (UInt64 × GuestMem)` Lean contract (where `none` models a
    `GuestMem.load`/`GuestMem.store` access violation) into `LcnfOutcome`. -/
def memOptionToLcnfOutcome : Option (UInt64 × GuestMem) → LcnfOutcome
  | some (v, m) => .ok v m
  | none        => .trap .accessViolation

/-- Exact non-collapsing outcome relation for stateful `Option (UInt64 × GuestMem)` contracts
    that mix `GuestMem` traps (`.trap .accessViolation`) and explicit `none` aborts (`.abort errCode _`):
    - `some (v, m)` requires exact `.ok v m`,
    - `none` requires either `.abort errCode _` or `.trap .accessViolation`,
    - NEVER collapses `.typeError`, `.outOfFuel`, or unrelated `.trap` codes into `none`! -/
def LcnfMatchesOptionState (errCode : UInt64) : LcnfOutcome → Option (UInt64 × GuestMem) → Prop
  | .ok v m,                some (v', m') => v = v' ∧ m = m'
  | .abort code _,          none          => code = errCode
  | .trap .accessViolation, none          => True
  | _,                      _             => False

theorem lcnfMatchesOptionState_ne_outOfFuel {errCode : UInt64} {o : LcnfOutcome}
    {opt : Option (UInt64 × GuestMem)} (h : LcnfMatchesOptionState errCode o opt) :
    o ≠ .outOfFuel := by
  cases o <;> cases opt <;> simp [LcnfMatchesOptionState] at h ⊢

theorem lcnfMatchesOptionState_rejects_typeError (errCode : UInt64) (opt : Option (UInt64 × GuestMem)) :
    ¬ LcnfMatchesOptionState errCode .typeError opt := by
  cases opt <;> simp [LcnfMatchesOptionState]

theorem lcnfMatchesOptionState_rejects_divTrap (errCode : UInt64) (opt : Option (UInt64 × GuestMem)) :
    ¬ LcnfMatchesOptionState errCode (.trap .divByZeroOrOverflow) opt := by
  cases opt <;> simp [LcnfMatchesOptionState]

theorem optionU64ToLcnfOutcome_ne_outOfFuel (errCode : UInt64) (mem : GuestMem) (o : Option UInt64) :
    optionU64ToLcnfOutcome errCode mem o ≠ .outOfFuel := by
  cases o <;> simp [optionU64ToLcnfOutcome]

theorem memOptionToLcnfOutcome_ne_outOfFuel (o : Option (UInt64 × GuestMem)) :
    memOptionToLcnfOutcome o ≠ .outOfFuel := by
  cases o <;> simp [memOptionToLcnfOutcome]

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

/-- Proof-producing simproc reducing `effMemAddr base off` for any concrete signed 16-bit
    literal `off ∈ [-32768, 32767]` into `base` (`0`), `base + k` (`1 ≤ k ≤ 32767`), or
    `base - k` (`1 ≤ k ≤ 32768`) using kernel-verified bridge theorems. -/
simproc_decl reduceEffMemAddr (effMemAddr _ _) := fun e => do
  let args := e.getAppArgs
  if args.size != 2 then return .continue
  let base := args[0]!
  let offE := args[1]!.consumeMData
  let ofn := offE.getAppFn
  let oargs := offE.getAppArgs
  if ofn.isConstOf ``OfNat.ofNat && oargs.size == 3 then
    if let some n := oargs[1]!.rawNatLit? then
      if n == 0 then
        return .visit { expr := base, proof? := some (mkApp (mkConst ``effMemAddr_zero) base) }
      else if n < 32768 then
        let nE := mkRawNatLit n
        let rhs ← mkAppM ``HAdd.hAdd #[base, ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt64, nE, none]]
        let pf := mkApp3 (mkConst ``effMemAddr_ofNat) base nE
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        return .visit { expr := rhs, proof? := some pf }
  else if ofn.isConstOf ``Neg.neg && oargs.size == 3 then
    let inner := oargs[2]!.consumeMData
    if inner.getAppFn.isConstOf ``OfNat.ofNat && inner.getAppArgs.size == 3 then
      if let some n := inner.getAppArgs[1]!.rawNatLit? then
        if n ≤ 32768 then
          let nE := mkRawNatLit n
          let rhs ← mkAppM ``HSub.hSub #[base, ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt64, nE, none]]
          let pf := mkApp3 (mkConst ``effMemAddr_neg_ofNat) base nE
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          return .visit { expr := rhs, proof? := some pf }
  return .continue

theorem uint64_shl_mask63 (a b : UInt64) : a <<< (b &&& 63) = a <<< b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hmod : (b.toNat &&& 63) % 64 = b.toNat % 64 := by
    have hpow : (63 : Nat) = 2 ^ 6 - 1 := by decide
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
    simp
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and, BitVec.toNat_umod,
    BitVec.toNat_shiftLeft, BitVec.toNat_and, hmod]

theorem uint64_shr_mask63 (a b : UInt64) : a >>> (b &&& 63) = a >>> b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hmod : (b.toNat &&& 63) % 64 = b.toNat % 64 := by
    have hpow : (63 : Nat) = 2 ^ 6 - 1 := by decide
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
    simp
  simp [UInt64.toBitVec_shiftRight, UInt64.toBitVec_and, BitVec.toNat_umod,
    BitVec.toNat_ushiftRight, BitVec.toNat_and, hmod]

theorem if_evalJcc64_eq {α : Type _} (a b : UInt64) (t f : α) :
    (if evalJcc64 .eq a b = true then t else f) = (if a = b then t else f) := by
  simp [evalJcc64]

theorem if_evalJcc64_ne {α : Type _} (a b : UInt64) (t f : α) :
    (if evalJcc64 .ne a b = true then t else f) = (if a ≠ b then t else f) := by
  simp [evalJcc64]

theorem if_evalJcc64_lt {α : Type _} (a b : UInt64) (t f : α) :
    (if evalJcc64 .lt a b = true then t else f) = (if a < b then t else f) := by
  simp [evalJcc64]

theorem if_evalJcc64_le {α : Type _} (a b : UInt64) (t f : α) :
    (if evalJcc64 .le a b = true then t else f) = (if a ≤ b then t else f) := by
  simp [evalJcc64]

theorem if_evalJcc64_gt {α : Type _} (a b : UInt64) (t f : α) :
    (if evalJcc64 .gt a b = true then t else f) = (if a > b then t else f) := by
  simp [evalJcc64]

theorem if_evalJcc64_ge {α : Type _} (a b : UInt64) (t f : α) :
    (if evalJcc64 .ge a b = true then t else f) = (if a ≥ b then t else f) := by
  simp [evalJcc64]

theorem if_evalJcc64_set {α : Type _} (a b : UInt64) (t f : α) :
    (if evalJcc64 .set a b = true then t else f) = (if (a &&& b) ≠ 0 then t else f) := by
  simp [evalJcc64]

theorem evalPrimOp_set_bool01 (a b : UInt64) :
    evalPrimOp .cmpNe (a &&& b) 0 = some (if evalJcc64 .set a b = true then 1 else 0) := by
  simp [evalPrimOp, evalJcc64]

theorem if_xor1_bool01 {α : Type _} (b : Bool) (t f : α) :
    (if (((if b = true then (1 : UInt64) else 0) ^^^ 1) ≠ 0) then t else f) =
      (if b = true then f else t) := by
  cases b <;> simp

theorem if_xor1_prop01 {α : Type _} (p : Prop) [Decidable p] (t f : α) :
    (if (((if p then (1 : UInt64) else 0) ^^^ 1) ≠ 0) then t else f) =
      (if p then f else t) := by
  by_cases hp : p <;> simp [hp]

theorem evalJcc64_ne_bool01 (b : Bool) :
    evalJcc64 .ne (if b = true then (1 : UInt64) else 0) 0 = b := by
  cases b <;> decide

theorem evalJcc64_eq_bool01 (b : Bool) :
    evalJcc64 .eq (if b = true then (1 : UInt64) else 0) 0 = !b := by
  cases b <;> decide

theorem if_bool_not {α : Type _} (b : Bool) (t f : α) :
    (if (!b) = true then t else f) = (if b = true then f else t) := by
  cases b <;> rfl

theorem if_beq_u64_true {α : Type _} (a b : UInt64) (t f : α) :
    (if (a == b) = true then t else f) = (if a = b then t else f) := by
  simp

theorem if_bne_u64_true {α : Type _} (a b : UInt64) (t f : α) :
    (if (a != b) = true then t else f) = (if a ≠ b then t else f) := by
  simp

theorem cond_eq_ite_bool {α : Type _} (b : Bool) (t f : α) :
    cond b t f = (if b = true then t else f) := by
  cases b <;> rfl

theorem if_not_prop_eq {α : Type _} (p : Prop) [Decidable p] (t f : α) :
    (if ¬p then t else f) = (if p then f else t) := by
  by_cases hp : p <;> simp [hp]

theorem lcnfQty_bne_self (q : LcnfQty) : (q != q) = false := by
  cases q <;> decide

theorem evalLcnfFun_fuel_mono {fuel fuel' : Nat} {f : LcnfFun}
    {argVals : List UInt64} {mem0 : GuestMem} {res : LcnfOutcome}
    (h : evalLcnfFun fuel f argVals mem0 = res)
    (hne : res ≠ .outOfFuel) (hle : fuel ≤ fuel') :
    evalLcnfFun fuel' f argVals mem0 = res := by
  unfold evalLcnfFun evalLcnfFunWithGhost at h ⊢
  cases hinit : initFunEnvWithGhost f.params argVals mem0 (fun _ => some .erased) with
  | none =>
    simp only [hinit] at h ⊢
    exact h
  | some env =>
    simp only [hinit] at h ⊢
    exact evalLcnf_fuel_mono h hne hle

theorem evalLcnfFun_ne_outOfFuel_of_eq {fuel : Nat} {f : LcnfFun}
    {argVals : List UInt64} {mem0 : GuestMem} {res : LcnfOutcome}
    (h : evalLcnfFun fuel f argVals mem0 = res) (hne : res ≠ .outOfFuel) :
    evalLcnfFun fuel f argVals mem0 ≠ .outOfFuel := by
  rw [h]; exact hne

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.effMemAddr_ofNat
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.effMemAddr_neg_ofNat
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.uint64_shl_mask63
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.uint64_shr_mask63
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.lcnfMatchesOptionState_ne_outOfFuel
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.evalPrimOp_set_bool01

/-! ### 2. `LcnfCode` Fuel Bound & AST-to-Syntax Quoter -/

mutual
/-- Conservative upper bound on dynamic `evalLcnf` steps along any non-looping path. -/
def codeFuelBound : LcnfCode → Nat
  | .letVal _ _ body => 1 + codeFuelBound body
  | .letMemLoad _ _ _ _ _ _ body => 1 + codeFuelBound body
  | .letMemStore _ _ _ _ _ _ body => 1 + codeFuelBound body
  | .assertGuard _ _ _ _ _ body => 1 + codeFuelBound body
  | .jpDecl _ _ jpBody body => 2 + codeFuelBound jpBody + codeFuelBound body
  | .jpLoop _ _ _ loopBody => 2 + codeFuelBound loopBody
  | .jmp _ _ => 1
  | .ifCond _ _ _ t f => 1 + Nat.max (codeFuelBound t) (codeFuelBound f)
  | .casesTag _ arms defArm =>
    1 + Nat.max (codeFuelBoundArms arms) (codeFuelBound defArm)
  | .abortWith _ _ => 1
  | .ret _ _ => 1

def codeFuelBoundArms : List (UInt64 × LcnfCode) → Nat
  | [] => 0
  | (_, c) :: rest => Nat.max (codeFuelBound c) (codeFuelBoundArms rest)
end

private def natToTerm (n : Nat) : Term :=
  Syntax.mkNumLit (toString n)

private def u64ToTerm (v : UInt64) : CommandElabM Term := do
  `((($(natToTerm v.toNat) : UInt64)))

private def int16ToTerm (off : Int16) : CommandElabM Term := do
  if off.toInt ≥ 0 then
    `((($(natToTerm off.toInt.toNat) : Int16)))
  else
    `((-($(natToTerm (-off.toInt).toNat) : Int16)))

private def qtyToTerm : LcnfQty → CommandElabM Term
  | .zero => ``(Trjitt.Lcnf.LcnfQty.zero)
  | .one  => ``(Trjitt.Lcnf.LcnfQty.one)
  | .many => ``(Trjitt.Lcnf.LcnfQty.many)

private def paramToTerm (p : LcnfParam) : CommandElabM Term := do
  let q ← qtyToTerm p.qty
  ``(Trjitt.Lcnf.LcnfParam.mk $(natToTerm p.id) $q)

private def argToTerm : LcnfArg → CommandElabM Term
  | .var id   => ``(Trjitt.Lcnf.LcnfArg.var $(natToTerm id))
  | .litU64 v => do
    let vt ← u64ToTerm v
    ``(Trjitt.Lcnf.LcnfArg.litU64 $vt)
  | .erased   => ``(Trjitt.Lcnf.LcnfArg.erased)

private def primOpToTerm : LcnfPrimOp → CommandElabM Term
  | .add64         => ``(Trjitt.Lcnf.LcnfPrimOp.add64)
  | .sub64         => ``(Trjitt.Lcnf.LcnfPrimOp.sub64)
  | .mul64         => ``(Trjitt.Lcnf.LcnfPrimOp.mul64)
  | .udiv64Checked => ``(Trjitt.Lcnf.LcnfPrimOp.udiv64Checked)
  | .umod64Checked => ``(Trjitt.Lcnf.LcnfPrimOp.umod64Checked)
  | .sdiv64Checked => ``(Trjitt.Lcnf.LcnfPrimOp.sdiv64Checked)
  | .smod64Checked => ``(Trjitt.Lcnf.LcnfPrimOp.smod64Checked)
  | .and64         => ``(Trjitt.Lcnf.LcnfPrimOp.and64)
  | .or64          => ``(Trjitt.Lcnf.LcnfPrimOp.or64)
  | .xor64         => ``(Trjitt.Lcnf.LcnfPrimOp.xor64)
  | .shl64         => ``(Trjitt.Lcnf.LcnfPrimOp.shl64)
  | .shr64         => ``(Trjitt.Lcnf.LcnfPrimOp.shr64)
  | .arsh64        => ``(Trjitt.Lcnf.LcnfPrimOp.arsh64)
  | .add32         => ``(Trjitt.Lcnf.LcnfPrimOp.add32)
  | .sub32         => ``(Trjitt.Lcnf.LcnfPrimOp.sub32)
  | .mul32         => ``(Trjitt.Lcnf.LcnfPrimOp.mul32)
  | .udiv32Checked => ``(Trjitt.Lcnf.LcnfPrimOp.udiv32Checked)
  | .umod32Checked => ``(Trjitt.Lcnf.LcnfPrimOp.umod32Checked)
  | .and32         => ``(Trjitt.Lcnf.LcnfPrimOp.and32)
  | .or32          => ``(Trjitt.Lcnf.LcnfPrimOp.or32)
  | .xor32         => ``(Trjitt.Lcnf.LcnfPrimOp.xor32)
  | .shl32         => ``(Trjitt.Lcnf.LcnfPrimOp.shl32)
  | .shr32         => ``(Trjitt.Lcnf.LcnfPrimOp.shr32)
  | .arsh32        => ``(Trjitt.Lcnf.LcnfPrimOp.arsh32)
  | .cmpEq         => ``(Trjitt.Lcnf.LcnfPrimOp.cmpEq)
  | .cmpNe         => ``(Trjitt.Lcnf.LcnfPrimOp.cmpNe)
  | .cmpLt         => ``(Trjitt.Lcnf.LcnfPrimOp.cmpLt)
  | .cmpLe         => ``(Trjitt.Lcnf.LcnfPrimOp.cmpLe)
  | .cmpGt         => ``(Trjitt.Lcnf.LcnfPrimOp.cmpGt)
  | .cmpGe         => ``(Trjitt.Lcnf.LcnfPrimOp.cmpGe)
  | .cmpUlt        => ``(Trjitt.Lcnf.LcnfPrimOp.cmpUlt)
  | .cmpUle        => ``(Trjitt.Lcnf.LcnfPrimOp.cmpUle)
  | .cmpUgt        => ``(Trjitt.Lcnf.LcnfPrimOp.cmpUgt)
  | .cmpUge        => ``(Trjitt.Lcnf.LcnfPrimOp.cmpUge)

private def memWidthToTerm : MemWidth → CommandElabM Term
  | .b1 => ``(Trjitt.Sbpf.MemWidth.b1)
  | .b2 => ``(Trjitt.Sbpf.MemWidth.b2)
  | .b4 => ``(Trjitt.Sbpf.MemWidth.b4)
  | .b8 => ``(Trjitt.Sbpf.MemWidth.b8)

private def jmpCondToTerm : JmpCond → CommandElabM Term
  | .eq  => ``(Trjitt.Sbpf.JmpCond.eq)
  | .gt  => ``(Trjitt.Sbpf.JmpCond.gt)
  | .ge  => ``(Trjitt.Sbpf.JmpCond.ge)
  | .set => ``(Trjitt.Sbpf.JmpCond.set)
  | .ne  => ``(Trjitt.Sbpf.JmpCond.ne)
  | .sgt => ``(Trjitt.Sbpf.JmpCond.sgt)
  | .sge => ``(Trjitt.Sbpf.JmpCond.sge)
  | .lt  => ``(Trjitt.Sbpf.JmpCond.lt)
  | .le  => ``(Trjitt.Sbpf.JmpCond.le)
  | .slt => ``(Trjitt.Sbpf.JmpCond.slt)
  | .sle => ``(Trjitt.Sbpf.JmpCond.sle)

private def endianToTerm : EndianKind → CommandElabM Term
  | .le16 => ``(Trjitt.Sbpf.EndianKind.le16)
  | .le32 => ``(Trjitt.Sbpf.EndianKind.le32)
  | .le64 => ``(Trjitt.Sbpf.EndianKind.le64)
  | .be16 => ``(Trjitt.Sbpf.EndianKind.be16)
  | .be32 => ``(Trjitt.Sbpf.EndianKind.be32)
  | .be64 => ``(Trjitt.Sbpf.EndianKind.be64)

private def rhsToTerm : LcnfLetRhs → CommandElabM Term
  | .arg a => do
    let at' ← argToTerm a
    ``(Trjitt.Lcnf.LcnfLetRhs.arg $at')
  | .primOp op l r => do
    let opt ← primOpToTerm op
    let lt ← argToTerm l
    let rt ← argToTerm r
    ``(Trjitt.Lcnf.LcnfLetRhs.primOp $opt $lt $rt)
  | .endian k a => do
    let kt ← endianToTerm k
    let at' ← argToTerm a
    ``(Trjitt.Lcnf.LcnfLetRhs.endian $kt $at')
  | .erasedProof => ``(Trjitt.Lcnf.LcnfLetRhs.erasedProof)

private def listToTerm (ts : List Term) : CommandElabM Term := do
  `([$ts.toArray,*])

private partial def codeToTerm : LcnfCode → CommandElabM Term
  | .letVal p rhs body => do
    let pt ← paramToTerm p
    let rt ← rhsToTerm rhs
    let bt ← codeToTerm body
    ``(Trjitt.Lcnf.LcnfCode.letVal $pt $rt $bt)
  | .letMemLoad vp tp w addr off tokIn body => do
    let vpt ← paramToTerm vp
    let tpt ← paramToTerm tp
    let wt ← memWidthToTerm w
    let at' ← argToTerm addr
    let offt ← int16ToTerm off
    let tokt ← argToTerm tokIn
    let bt ← codeToTerm body
    ``(Trjitt.Lcnf.LcnfCode.letMemLoad $vpt $tpt $wt $at' $offt $tokt $bt)
  | .letMemStore tp w addr off val tokIn body => do
    let tpt ← paramToTerm tp
    let wt ← memWidthToTerm w
    let at' ← argToTerm addr
    let offt ← int16ToTerm off
    let vt ← argToTerm val
    let tokt ← argToTerm tokIn
    let bt ← codeToTerm body
    ``(Trjitt.Lcnf.LcnfCode.letMemStore $tpt $wt $at' $offt $vt $tokt $bt)
  | .assertGuard cond l r errCode tok body => do
    let ct ← jmpCondToTerm cond
    let lt ← argToTerm l
    let rt ← argToTerm r
    let et ← u64ToTerm errCode
    let tokt ← argToTerm tok
    let bt ← codeToTerm body
    ``(Trjitt.Lcnf.LcnfCode.assertGuard $ct $lt $rt $et $tokt $bt)
  | .jpDecl jpId params jpBody body => do
    let pts ← params.mapM paramToTerm
    let plist ← listToTerm pts
    let jbt ← codeToTerm jpBody
    let bt ← codeToTerm body
    ``(Trjitt.Lcnf.LcnfCode.jpDecl $(natToTerm jpId) $plist $jbt $bt)
  | .jpLoop jpId params initArgs loopBody => do
    let pts ← params.mapM paramToTerm
    let plist ← listToTerm pts
    let ats ← initArgs.mapM argToTerm
    let alist ← listToTerm ats
    let lbt ← codeToTerm loopBody
    ``(Trjitt.Lcnf.LcnfCode.jpLoop $(natToTerm jpId) $plist $alist $lbt)
  | .jmp jpId args => do
    let ats ← args.mapM argToTerm
    let alist ← listToTerm ats
    ``(Trjitt.Lcnf.LcnfCode.jmp $(natToTerm jpId) $alist)
  | .ifCond cond l r t f => do
    let ct ← jmpCondToTerm cond
    let lt ← argToTerm l
    let rt ← argToTerm r
    let tt ← codeToTerm t
    let ft ← codeToTerm f
    ``(Trjitt.Lcnf.LcnfCode.ifCond $ct $lt $rt $tt $ft)
  | .casesTag scrut arms defArm => do
    let st ← argToTerm scrut
    let armTs ← arms.mapM fun (tag, c) => do
      let tt ← u64ToTerm tag
      let ct ← codeToTerm c
      `(($tt, $ct))
    let alist ← listToTerm armTs
    let dt ← codeToTerm defArm
    ``(Trjitt.Lcnf.LcnfCode.casesTag $st $alist $dt)
  | .abortWith errCode tok => do
    let et ← u64ToTerm errCode
    let tokt ← argToTerm tok
    ``(Trjitt.Lcnf.LcnfCode.abortWith $et $tokt)
  | .ret rv tok => do
    let rvt ← argToTerm rv
    let tokt ← argToTerm tok
    ``(Trjitt.Lcnf.LcnfCode.ret $rvt $tokt)

private def funToTerm (f : LcnfFun) : CommandElabM Term := do
  let nameLit := Syntax.mkStrLit f.name
  let pts ← f.params.mapM paramToTerm
  let plist ← listToTerm pts
  let bt ← codeToTerm f.body
  ``(Trjitt.Lcnf.LcnfFun.mk $nameLit $plist $bt)

/-! ### 3. Kernel `Expr` → Quantitative `LcnfCode` Reflector (`MetaM`) -/

private inductive RetKind where
  | u64
  | optionU64
  | optionState
  | lcnfOutcome
  deriving Repr, DecidableEq

private inductive ReflectedBinding where
  | scalar     (arg : LcnfArg)
  | boolScalar (arg : LcnfArg)
  | memVar     (gen : Nat)
  | erased
  deriving Repr

private structure ReflectState where
  nextVar         : Nat := 0
  nextJp          : Nat := 0
  hasExplicitNone : Bool := false
  abortErrCode    : UInt64 := 1
  deriving Inhabited

private abbrev ReflectM := StateRefT ReflectState MetaM

private def freshVar : ReflectM Nat := do
  let st ← get
  set { st with nextVar := st.nextVar + 1 }
  return st.nextVar

private def freshJp : ReflectM Nat := do
  let st ← get
  set { st with nextJp := st.nextJp + 1 }
  return st.nextJp

private abbrev FVarMap := Std.HashMap FVarId ReflectedBinding

private def isUInt64Type (ty : Expr) : MetaM Bool :=
  Meta.isDefEq ty (mkConst ``UInt64)

private def isBoolType (ty : Expr) : MetaM Bool :=
  Meta.isDefEq ty (mkConst ``Bool)

private def isGuestMemType (ty : Expr) : MetaM Bool :=
  Meta.isDefEq ty (mkConst ``Trjitt.Sbpf.GuestMem)

private def classifyRetType (ty : Expr) : MetaM RetKind := do
  let ty ← whnf ty
  if ← Meta.isDefEq ty (mkConst ``UInt64) then
    return .u64
  if ← Meta.isDefEq ty (mkApp (mkConst ``Option [Level.zero]) (mkConst ``UInt64)) then
    return .optionU64
  let prodTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``UInt64) (mkConst ``Trjitt.Sbpf.GuestMem)
  if ← Meta.isDefEq ty (mkApp (mkConst ``Option [Level.zero]) prodTy) then
    return .optionState
  if ← Meta.isDefEq ty (mkConst ``Trjitt.Lcnf.LcnfOutcome) then
    return .lcnfOutcome
  throwError m!"#trjitt_reflect_def: unsupported return type `{ty}` (expected `UInt64`, `Option UInt64`, `Option (UInt64 × GuestMem)`, or `LcnfOutcome`)"

/-- Extract a concrete `UInt64` literal from elaborated Lean `Expr`s (`OfNat.ofNat`,
    `UInt64.ofNat`, `UInt64.ofBitVec (BitVec.ofNat 64 n)`). -/
private def extractU64Lit? (e : Expr) : Option UInt64 :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName? with
  | some ``OfNat.ofNat =>
    if args.size == 3 then
      args[1]!.rawNatLit?.map UInt64.ofNat
    else none
  | some ``UInt64.ofNat =>
    if args.size == 1 then
      args[0]!.rawNatLit?.map UInt64.ofNat
    else none
  | some ``UInt64.ofBitVec =>
    if args.size == 1 then
      let inner := args[0]!.consumeMData
      if inner.getAppFn.isConstOf ``BitVec.ofNat && inner.getAppArgs.size == 2 then
        inner.getAppArgs[1]!.rawNatLit?.map UInt64.ofNat
      else none
    else none
  | _ => none

/-- Extract a concrete `MemWidth` constructor from an `Expr`. -/
private def extractMemWidth (e : Expr) : MetaM MemWidth := do
  let e ← whnf e
  match e.constName? with
  | some ``Trjitt.Sbpf.MemWidth.b1 => return .b1
  | some ``Trjitt.Sbpf.MemWidth.b2 => return .b2
  | some ``Trjitt.Sbpf.MemWidth.b4 => return .b4
  | some ``Trjitt.Sbpf.MemWidth.b8 => return .b8
  | _ => throwError m!"#trjitt_reflect_def: expected concrete `MemWidth`, got `{e}`"

/-- Recognize binary 64-bit arithmetic, bitwise, and shift combinators on `UInt64`. -/
private def matchU64BinOp? (e : Expr) : MetaM (Option (LcnfPrimOp × Expr × Expr)) := do
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  let some name := fn.constName? | return none
  let check2 (op : LcnfPrimOp) : MetaM (Option (LcnfPrimOp × Expr × Expr)) := do
    if args.size == 2 then return some (op, args[0]!, args[1]!) else return none
  let checkTypeclass (op : LcnfPrimOp) (arity : Nat) : MetaM (Option (LcnfPrimOp × Expr × Expr)) := do
    if args.size == arity then
      let a := args[arity - 2]!
      let b := args[arity - 1]!
      if (← isUInt64Type (← inferType a)) && (← isUInt64Type (← inferType b)) then
        return some (op, a, b)
    return none
  match name with
  | ``HAdd.hAdd               => checkTypeclass .add64 6
  | ``Add.add                 => checkTypeclass .add64 4
  | ``UInt64.add              => check2 .add64
  | ``HSub.hSub               => checkTypeclass .sub64 6
  | ``Sub.sub                 => checkTypeclass .sub64 4
  | ``UInt64.sub              => check2 .sub64
  | ``HMul.hMul               => checkTypeclass .mul64 6
  | ``Mul.mul                 => checkTypeclass .mul64 4
  | ``UInt64.mul              => check2 .mul64
  | ``HAnd.hAnd               => checkTypeclass .and64 6
  | ``AndOp.and               => checkTypeclass .and64 4
  | ``UInt64.land             => check2 .and64
  | ``HOr.hOr                 => checkTypeclass .or64 6
  | ``OrOp.or                 => checkTypeclass .or64 4
  | ``UInt64.lor              => check2 .or64
  | ``HXor.hXor               => checkTypeclass .xor64 6
  | ``XorOp.xor               => checkTypeclass .xor64 4
  | ``UInt64.xor              => check2 .xor64
  | ``HShiftLeft.hShiftLeft   => checkTypeclass .shl64 6
  | ``ShiftLeft.shiftLeft     => checkTypeclass .shl64 4
  | ``UInt64.shiftLeft        => check2 .shl64
  | ``HShiftRight.hShiftRight => checkTypeclass .shr64 6
  | ``ShiftRight.shiftRight   => checkTypeclass .shr64 4
  | ``UInt64.shiftRight       => check2 .shr64
  | _                         => return none

/-- Extract a concrete signed `Int16` literal (`OfNat.ofNat`, `Int16.ofNat`, `Neg.neg`,
    `Int16.neg`, or `Int16.ofInt` of `Int.ofNat`/`Int.negSucc`). -/
private partial def extractInt16Lit? (e : Expr) : Option Int16 :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName? with
  | some ``OfNat.ofNat =>
    if args.size == 3 then args[1]!.rawNatLit?.map Int16.ofNat else none
  | some ``Int16.ofNat =>
    if args.size == 1 then args[0]!.rawNatLit?.map Int16.ofNat else none
  | some ``Neg.neg =>
    if args.size == 3 then (extractInt16Lit? args[2]!).map (- ·) else none
  | some ``Int16.neg =>
    if args.size == 1 then (extractInt16Lit? args[0]!).map (- ·) else none
  | some ``Int16.ofInt =>
    if args.size == 1 then
      let inner := args[0]!.consumeMData
      let ifn := inner.getAppFn
      let iargs := inner.getAppArgs
      if ifn.isConstOf ``Int.ofNat && iargs.size == 1 then
        iargs[0]!.rawNatLit?.map Int16.ofNat
      else if ifn.isConstOf ``Int.negSucc && iargs.size == 1 then
        iargs[0]!.rawNatLit?.map (fun n => -(Int16.ofNat (n + 1)))
      else none
    else none
  | _ => none

/-- Split a memory address expression into `(baseExpr, off : Int16)` so sBPF load/store
    instructions use native signed 16-bit displacement offsets (`[-32768, 32767]`):
    - `effMemAddr base offLit` ↦ `(base, offLit)`
    - `base + k` for `1 ≤ k ≤ 32767` ↦ `(base, Int16.ofNat k)`
    - `base - k` for `1 ≤ k ≤ 32768` ↦ `(base, -(Int16.ofNat k))`
    - any other address expression ↦ `(addrExpr, 0)`. -/
private def splitMemAddrOffset (addrExpr : Expr) : MetaM (Expr × Int16) := do
  let e := addrExpr.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Trjitt.Lcnf.effMemAddr && args.size == 2 then
    if let some off := extractInt16Lit? args[1]! then
      return (args[0]!, off)
  if let some (op, lhs, rhs) ← matchU64BinOp? e then
    if let some k := extractU64Lit? rhs then
      match op with
      | .add64 =>
        if 0 < k.toNat && k.toNat < 32768 then
          return (lhs, Int16.ofNat k.toNat)
      | .sub64 =>
        if 0 < k.toNat && k.toNat ≤ 32768 then
          return (lhs, -(Int16.ofNat k.toNat))
      | _ => pure ()
  return (addrExpr, 0)

/-- Recognize 64-bit comparison combinators (`Prop`-valued or `Bool`-valued). -/
private def matchU64Cmp? (e : Expr) : MetaM (Option (JmpCond × Expr × Expr)) := do
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  let some name := fn.constName? | return none
  let checkU64 (cond : JmpCond) (a b : Expr) : MetaM (Option (JmpCond × Expr × Expr)) := do
    if (← isUInt64Type (← inferType a)) && (← isUInt64Type (← inferType b)) then
      return some (cond, a, b)
    else return none
  let checkNe (a b : Expr) : MetaM (Option (JmpCond × Expr × Expr)) := do
    if (← isUInt64Type (← inferType a)) && (← isUInt64Type (← inferType b)) then
      if extractU64Lit? b == some 0 then
        if let some (.and64, x, y) ← matchU64BinOp? a then
          return some (.set, x, y)
      return some (.ne, a, b)
    else return none
  match name with
  | ``Eq =>
    if args.size == 3 then checkU64 .eq args[1]! args[2]! else return none
  | ``Ne =>
    if args.size == 3 then checkNe args[1]! args[2]! else return none
  | ``LT.lt =>
    if args.size == 4 then checkU64 .lt args[2]! args[3]! else return none
  | ``LE.le =>
    if args.size == 4 then checkU64 .le args[2]! args[3]! else return none
  | ``GT.gt =>
    if args.size == 4 then checkU64 .gt args[2]! args[3]! else return none
  | ``GE.ge =>
    if args.size == 4 then checkU64 .ge args[2]! args[3]! else return none
  | ``BEq.beq =>
    if args.size == 4 then checkU64 .eq args[2]! args[3]! else return none
  | ``bne =>
    if args.size == 4 then checkNe args[2]! args[3]! else return none
  | ``UInt64.decLt =>
    if args.size == 2 then checkU64 .lt args[0]! args[1]! else return none
  | ``UInt64.decLe =>
    if args.size == 2 then checkU64 .le args[0]! args[1]! else return none
  | _ => return none

/-- Map comparison `JmpCond` to its `{0, 1}`-producing `LcnfPrimOp`; returns `none` for `.set`
    because `.set` (`(a &&& b) != 0`) requires an explicit `and64` followed by `cmpNe 0`,
    NEVER raw `.and64` (which can yield arbitrary nonzero bitmasks instead of `{0, 1}`). -/
private def jmpCondToPrimOp? : JmpCond → Option LcnfPrimOp
  | .eq  => some .cmpEq
  | .ne  => some .cmpNe
  | .lt  => some .cmpUlt
  | .le  => some .cmpUle
  | .gt  => some .cmpUgt
  | .ge  => some .cmpUge
  | .slt => some .cmpLt
  | .sle => some .cmpLe
  | .sgt => some .cmpGt
  | .sge => some .cmpGe
  | .set => none

/-- Lower any `JmpCond` into a canonical `{0, 1}` scalar `UInt64` in ANF. -/
private def emitJmpCondAsBoolScalar (jcc : JmpCond) (aL aR : LcnfArg) (tok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  match jmpCondToPrimOp? jcc with
  | some op =>
    let resId ← freshVar
    let rest ← cont (.var resId) tok
    return .letVal ⟨resId, .many⟩ (.primOp op aL aR) rest
  | none =>
    -- `.set`: test `(aL &&& aR) != 0`, producing canonical `{0, 1}`
    let maskId ← freshVar
    let resId ← freshVar
    let rest ← cont (.var resId) tok
    return .letVal ⟨maskId, .many⟩ (.primOp .and64 aL aR)
      (.letVal ⟨resId, .many⟩ (.primOp .cmpNe (.var maskId) (.litU64 0)) rest)

/-- Unfold generated `match_N` matcher applications into their underlying `Option.casesOn`
    / `Bool.casesOn` without unfolding arithmetic or `GuestMem` operations. -/
private def unfoldMatcherIfNeeded (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let some name := e.getAppFn.constName? | return e
  if ← Meta.isMatcher name then
    let e' ← Meta.deltaExpand e (fun n => n == name)
    return e'.headBeta.consumeMData
  return e

/-- Verify that `memExpr` refers to the currently active linear `GuestMem` generation `liveGen`. -/
private def expectLiveMemTok (env : FVarMap) (liveGen : Nat) (memExpr : Expr) : ReflectM Unit := do
  let memExpr := memExpr.consumeMData
  match memExpr with
  | .fvar fid =>
    match env.get? fid with
    | some (.memVar g) =>
      if g == liveGen then return ()
      else throwError m!"#trjitt_reflect_def: stale linear `GuestMem` variable `{memExpr}` (expected live generation #{liveGen}, got #{g})"
    | _ => throwError m!"#trjitt_reflect_def: `{memExpr}` is not a bound linear `GuestMem` token"
  | _ => throwError m!"#trjitt_reflect_def: expected linear `GuestMem` variable, got `{memExpr}`"

mutual
/-- Reflect a pure `UInt64` value expression in CPS/ANF style, threading `(liveGen, curTok)`. -/
private partial def reflectU64 (e : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let e ← unfoldMatcherIfNeeded e
  if let some v := extractU64Lit? e then
    return ← cont (.litU64 v) curTok
  match e with
  | .fvar fid =>
    match env.get? fid with
    | some (.scalar arg) => cont arg curTok
    | _ => throwError m!"#trjitt_reflect_def: unsupported or non-scalar `UInt64` variable `{e}`"
  | .letE name ty val body _ =>
    reflectLet name ty val body env liveGen curTok (fun env' gen' tok' body' =>
      reflectU64 body' env' gen' tok' cont)
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env liveGen curTok (fun env' gen' tok' body' =>
      reflectU64 body' env' gen' tok' cont)
  | _ =>
    if let some (op, lhs, rhs) ← matchU64BinOp? e then
      reflectU64 lhs env liveGen curTok fun aL tok1 =>
        reflectU64 rhs env liveGen tok1 fun aR tok2 => do
          let resId ← freshVar
          let rest ← cont (.var resId) tok2
          return .letVal ⟨resId, .many⟩ (.primOp op aL aR) rest
    else
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn.constName? with
      | some ``ite =>
        if args.size == 5 then
          reflectU64Branch args[1]! args[3]! args[4]! env liveGen curTok cont
        else throwError m!"#trjitt_reflect_def: unexpected `ite` arity in `{e}`"
      | some ``dite =>
        if args.size == 5 then
          reflectU64DiteBranch args[1]! args[3]! args[4]! env liveGen curTok cont
        else throwError m!"#trjitt_reflect_def: unexpected `dite` arity in `{e}`"
      | some ``cond =>
        if args.size == 4 then
          reflectU64BoolBranch args[1]! args[2]! args[3]! env liveGen curTok cont
        else throwError m!"#trjitt_reflect_def: unexpected `cond` arity in `{e}`"
      | some ``Bool.casesOn =>
        if args.size == 4 then
          -- `Bool.casesOn motive scrut falseCase trueCase`
          reflectU64BoolBranch args[1]! args[3]! args[2]! env liveGen curTok cont
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.casesOn` arity in `{e}`"
      | _ =>
        throwError m!"#trjitt_reflect_def: unsupported `UInt64` expression `{e}`"

/-- Non-tail `ite` producing a `UInt64` via a fresh lexical `jpDecl` join point
    (avoiding exponential continuation duplication and preserving QTT linearity). -/
private partial def reflectU64Branch (propCond thenE elseE : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let jpId ← freshJp
  let resId ← freshVar
  let tokJp ← freshVar
  let jpBody ← cont (.var resId) tokJp
  let jmpCont : LcnfArg → Nat → ReflectM LcnfCode := fun v t =>
    return .jmp jpId [v, .var t]
  let body ← reflectPropBranch propCond env liveGen curTok
    (fun tokT => reflectU64 thenE env liveGen tokT jmpCont)
    (fun tokF => reflectU64 elseE env liveGen tokF jmpCont)
  return .jpDecl jpId [⟨resId, .many⟩, ⟨tokJp, .one⟩] jpBody body

private partial def reflectU64DiteBranch (propCond thenLam elseLam : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let jpId ← freshJp
  let resId ← freshVar
  let tokJp ← freshVar
  let jpBody ← cont (.var resId) tokJp
  let jmpCont : LcnfArg → Nat → ReflectM LcnfCode := fun v t =>
    return .jmp jpId [v, .var t]
  let body ← reflectPropBranch propCond env liveGen curTok
    (fun tokT => reflectErasedProofLam thenLam env tokT fun envT tokT' eT =>
      reflectU64 eT envT liveGen tokT' jmpCont)
    (fun tokF => reflectErasedProofLam elseLam env tokF fun envF tokF' eF =>
      reflectU64 eF envF liveGen tokF' jmpCont)
  return .jpDecl jpId [⟨resId, .many⟩, ⟨tokJp, .one⟩] jpBody body

private partial def reflectU64BoolBranch (boolCond thenE elseE : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let jpId ← freshJp
  let resId ← freshVar
  let tokJp ← freshVar
  let jpBody ← cont (.var resId) tokJp
  let jmpCont : LcnfArg → Nat → ReflectM LcnfCode := fun v t =>
    return .jmp jpId [v, .var t]
  let body ← reflectBoolBranch boolCond env liveGen curTok
    (fun tokT => reflectU64 thenE env liveGen tokT jmpCont)
    (fun tokF => reflectU64 elseE env liveGen tokF jmpCont)
  return .jpDecl jpId [⟨resId, .many⟩, ⟨tokJp, .one⟩] jpBody body

/-- Peel a `Prop`-typed lambda `(h : P) => body` (e.g. from `dite`), emitting a `.zero`
    erased binding so proof hypotheses are visibly erased in the generated LCNF. -/
private partial def reflectErasedProofLam (lamE : Expr) (env : FVarMap) (curTok : Nat)
    (k : FVarMap → Nat → Expr → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let lamE := lamE.consumeMData
  match lamE with
  | .lam name dom body bi =>
    withLocalDecl name bi dom fun fvar => do
      let pid ← freshVar
      let env' := env.insert fvar.fvarId! .erased
      let rest ← k env' curTok (body.instantiate1 fvar)
      return .letVal ⟨pid, .zero⟩ .erasedProof rest
  | _ => k env curTok lamE

/-- Reflect a `Bool`-typed expression to a `{0, 1}` scalar `UInt64` in ANF. -/
private partial def reflectBoolAsScalar (e : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let e ← unfoldMatcherIfNeeded e
  match e with
  | .fvar fid =>
    match env.get? fid with
    | some (.boolScalar arg) => cont arg curTok
    | _ => throwError m!"#trjitt_reflect_def: unsupported `Bool` variable `{e}`"
  | .letE name ty val body _ =>
    reflectLet name ty val body env liveGen curTok (fun env' gen' tok' body' =>
      reflectBoolAsScalar body' env' gen' tok' cont)
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env liveGen curTok (fun env' gen' tok' body' =>
      reflectBoolAsScalar body' env' gen' tok' cont)
  | _ =>
    if e.isConstOf ``Bool.true then
      return ← cont (.litU64 1) curTok
    if e.isConstOf ``Bool.false then
      return ← cont (.litU64 0) curTok
    if let some (jcc, lhs, rhs) ← matchU64Cmp? e then
      reflectU64 lhs env liveGen curTok fun aL tok1 =>
        reflectU64 rhs env liveGen tok1 fun aR tok2 =>
          emitJmpCondAsBoolScalar jcc aL aR tok2 cont
    else
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn.constName? with
      | some ``decide =>
        if args.size == 2 then
          if let some (jcc, lhs, rhs) ← matchU64Cmp? args[0]! then
            reflectU64 lhs env liveGen curTok fun aL tok1 =>
              reflectU64 rhs env liveGen tok1 fun aR tok2 =>
                emitJmpCondAsBoolScalar jcc aL aR tok2 cont
          else
            throwError m!"#trjitt_reflect_def: unsupported `decide` predicate `{args[0]!}`"
        else throwError m!"#trjitt_reflect_def: unexpected `decide` arity in `{e}`"
      | some ``Bool.not =>
        if args.size == 1 then
          reflectBoolAsScalar args[0]! env liveGen curTok fun aB tok1 => do
            let resId ← freshVar
            let rest ← cont (.var resId) tok1
            return .letVal ⟨resId, .many⟩ (.primOp .xor64 aB (.litU64 1)) rest
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.not` arity in `{e}`"
      | some ``Bool.and =>
        if args.size == 2 then
          reflectBoolAsScalar args[0]! env liveGen curTok fun aL tok1 =>
            reflectBoolAsScalar args[1]! env liveGen tok1 fun aR tok2 => do
              let resId ← freshVar
              let rest ← cont (.var resId) tok2
              return .letVal ⟨resId, .many⟩ (.primOp .and64 aL aR) rest
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.and` arity in `{e}`"
      | some ``Bool.or =>
        if args.size == 2 then
          reflectBoolAsScalar args[0]! env liveGen curTok fun aL tok1 =>
            reflectBoolAsScalar args[1]! env liveGen tok1 fun aR tok2 => do
              let resId ← freshVar
              let rest ← cont (.var resId) tok2
              return .letVal ⟨resId, .many⟩ (.primOp .or64 aL aR) rest
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.or` arity in `{e}`"
      | _ =>
        throwError m!"#trjitt_reflect_def: unsupported `Bool` expression `{e}`"

/-- Branch directly on a `Bool`-valued condition into `thenK` / `elseK`. -/
private partial def reflectBoolBranch (bExpr : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (thenK elseK : Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let bExpr ← unfoldMatcherIfNeeded bExpr
  if bExpr.isConstOf ``Bool.true then
    return ← thenK curTok
  if bExpr.isConstOf ``Bool.false then
    return ← elseK curTok
  if let some (jcc, lhs, rhs) ← matchU64Cmp? bExpr then
    reflectU64 lhs env liveGen curTok fun aL tok1 =>
      reflectU64 rhs env liveGen tok1 fun aR tok2 => do
        let tCode ← thenK tok2
        let fCode ← elseK tok2
        return .ifCond jcc aL aR tCode fCode
  else
    let fn := bExpr.getAppFn
    let args := bExpr.getAppArgs
    match fn.constName? with
    | some ``decide =>
      if args.size == 2 then
        reflectPropBranch args[0]! env liveGen curTok thenK elseK
      else throwError m!"#trjitt_reflect_def: unexpected `decide` arity in `{bExpr}`"
    | some ``Bool.not =>
      if args.size == 1 then
        reflectBoolBranch args[0]! env liveGen curTok elseK thenK
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.not` arity in `{bExpr}`"
    | some ``Bool.and =>
      if args.size == 2 then
        reflectBoolBranch args[0]! env liveGen curTok
          (fun tok1 => reflectBoolBranch args[1]! env liveGen tok1 thenK elseK)
          elseK
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.and` arity in `{bExpr}`"
    | some ``Bool.or =>
      if args.size == 2 then
        reflectBoolBranch args[0]! env liveGen curTok
          thenK
          (fun tok1 => reflectBoolBranch args[1]! env liveGen tok1 thenK elseK)
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.or` arity in `{bExpr}`"
    | _ =>
      reflectBoolAsScalar bExpr env liveGen curTok fun aB tok1 => do
        let tCode ← thenK tok1
        let fCode ← elseK tok1
        return .ifCond .ne aB (.litU64 0) tCode fCode

/-- Branch directly on a `Prop`-valued condition (`=`, `≠`, `<`, `≤`, `>`, `≥`, `¬`, `∧`, `∨`,
    or `b = true` for `b : Bool`) into `thenK` / `elseK`. -/
private partial def reflectPropBranch (pExpr : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (thenK elseK : Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let pExpr := pExpr.consumeMData
  if let some (jcc, lhs, rhs) ← matchU64Cmp? pExpr then
    reflectU64 lhs env liveGen curTok fun aL tok1 =>
      reflectU64 rhs env liveGen tok1 fun aR tok2 => do
        let tCode ← thenK tok2
        let fCode ← elseK tok2
        return .ifCond jcc aL aR tCode fCode
  else
    let fn := pExpr.getAppFn
    let args := pExpr.getAppArgs
    match fn.constName? with
    | some ``Not =>
      if args.size == 1 then
        reflectPropBranch args[0]! env liveGen curTok elseK thenK
      else throwError m!"#trjitt_reflect_def: unexpected `Not` arity in `{pExpr}`"
    | some ``And =>
      if args.size == 2 then
        reflectPropBranch args[0]! env liveGen curTok
          (fun tok1 => reflectPropBranch args[1]! env liveGen tok1 thenK elseK)
          elseK
      else throwError m!"#trjitt_reflect_def: unexpected `And` arity in `{pExpr}`"
    | some ``Or =>
      if args.size == 2 then
        reflectPropBranch args[0]! env liveGen curTok
          thenK
          (fun tok1 => reflectPropBranch args[1]! env liveGen tok1 thenK elseK)
      else throwError m!"#trjitt_reflect_def: unexpected `Or` arity in `{pExpr}`"
    | some ``Eq =>
      if args.size == 3 && (← isBoolType args[0]!) then
        if args[2]!.consumeMData.isConstOf ``Bool.true then
          reflectBoolBranch args[1]! env liveGen curTok thenK elseK
        else if args[2]!.consumeMData.isConstOf ``Bool.false then
          reflectBoolBranch args[1]! env liveGen curTok elseK thenK
        else if args[1]!.consumeMData.isConstOf ``Bool.true then
          reflectBoolBranch args[2]! env liveGen curTok thenK elseK
        else if args[1]!.consumeMData.isConstOf ``Bool.false then
          reflectBoolBranch args[2]! env liveGen curTok elseK thenK
        else
          throwError m!"#trjitt_reflect_def: unsupported `Bool` equality condition `{pExpr}`"
      else
        throwError m!"#trjitt_reflect_def: unsupported equality condition `{pExpr}`"
    | _ =>
      throwError m!"#trjitt_reflect_def: unsupported `Prop` condition `{pExpr}`"

/-- Reflect a `let name : ty := val; body` binding (handling `Prop` erasure, `UInt64`,
    `Bool`, and live `GuestMem` alias bindings without mutating outer `fvarMap` entries). -/
private partial def reflectLet (name : Name) (ty val body : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (k : FVarMap → Nat → Nat → Expr → ReflectM LcnfCode) : ReflectM LcnfCode := do
  if ← Meta.isProp ty then
    withLocalDeclD name ty fun fvar => do
      let pid ← freshVar
      let env' := env.insert fvar.fvarId! .erased
      let rest ← k env' liveGen curTok (body.instantiate1 fvar)
      return .letVal ⟨pid, .zero⟩ .erasedProof rest
  else if ← isUInt64Type ty then
    reflectU64 val env liveGen curTok fun aVal tok1 =>
      withLocalDeclD name ty fun fvar => do
        let pid ← freshVar
        let env' := env.insert fvar.fvarId! (.scalar (.var pid))
        let rest ← k env' liveGen tok1 (body.instantiate1 fvar)
        return .letVal ⟨pid, .many⟩ (.arg aVal) rest
  else if ← isBoolType ty then
    reflectBoolAsScalar val env liveGen curTok fun aVal tok1 =>
      withLocalDeclD name ty fun fvar => do
        let pid ← freshVar
        let env' := env.insert fvar.fvarId! (.boolScalar (.var pid))
        let rest ← k env' liveGen tok1 (body.instantiate1 fvar)
        return .letVal ⟨pid, .many⟩ (.arg aVal) rest
  else if ← isGuestMemType ty then
    expectLiveMemTok env liveGen val
    withLocalDeclD name ty fun fvar => do
      let env' := env.insert fvar.fvarId! (.memVar liveGen)
      k env' liveGen curTok (body.instantiate1 fvar)
  else
    throwError m!"#trjitt_reflect_def: unsupported `let` binding `{name} : {ty}`"

/-- Reflect a `GuestMem.load` or `GuestMem.store` continuation (shared by `Option.casesOn`
    and `Option.bind` / `Bind.bind`). Outer `fvarMap` bindings are preserved immutably:
    - `GuestMem.load` advances only the LCNF linear token `tok1 → tokOut` at the same `liveGen`
      without rewriting any existing `FVarId` in `env`.
    - `GuestMem.store` advances `liveGen → liveGen + 1` and binds ONLY the fresh post-store `FVarId`,
      permanently invalidating every pre-store `GuestMem` variable. -/
private partial def reflectMemOpBind (retKind : RetKind) (scrut : Expr) (noneArm? : Option Expr)
    (someLam : Expr) (env : FVarMap) (liveGen curTok : Nat) : ReflectM LcnfCode := do
  let scrut := scrut.consumeMData
  let sfn := scrut.getAppFn
  let sargs := scrut.getAppArgs
  -- Check that `noneArm?` (if provided) matches trap/none semantics
  if let some noneArm := noneArm? then
    let na := noneArm.headBeta.consumeMData
    let okNone : Bool :=
      match retKind with
      | .optionState => na.getAppFn.isConstOf ``Option.none
      | .lcnfOutcome =>
        na.getAppFn.isConstOf ``Trjitt.Lcnf.LcnfOutcome.trap &&
        na.getAppArgs.size == 1 &&
        na.getAppArgs[0]!.consumeMData.isConstOf ``Trjitt.Sbpf.ExitCode.accessViolation
      | _ => false
    if !okNone then
      throwError m!"#trjitt_reflect_def: `GuestMem` failure arm `{noneArm}` must be `none` (for `Option (UInt64 × GuestMem)`) or `.trap .accessViolation` (for `LcnfOutcome`)"
  if sfn.isConstOf ``Trjitt.Sbpf.GuestMem.load && sargs.size == 3 then
    let memExpr := sargs[0]!
    let w ← extractMemWidth sargs[1]!
    let addrExpr := sargs[2]!
    expectLiveMemTok env liveGen memExpr
    let (baseExpr, memOff) ← splitMemAddrOffset addrExpr
    reflectU64 baseExpr env liveGen curTok fun addrArg tok1 => do
      let valId ← freshVar
      let tokOut ← freshVar
      let someLam := someLam.consumeMData
      match someLam with
      | .lam vName vDom vBody vBi =>
        withLocalDecl vName vBi vDom fun vfvar => do
          -- Preserve outer `env` bindings immutably (never overwrite `memExpr`'s FVarId);
          -- only bind the fresh scalar `vfvar` and advance LCNF token `tok1 → tokOut` at `liveGen`.
          let env' := env.insert vfvar.fvarId! (.scalar (.var valId))
          let bodyCode ← reflectTail retKind (vBody.instantiate1 vfvar) env' liveGen tokOut
          return .letMemLoad ⟨valId, .many⟩ ⟨tokOut, .one⟩ w addrArg memOff (.var tok1) bodyCode
      | _ =>
        throwError m!"#trjitt_reflect_def: expected lambda after `GuestMem.load`, got `{someLam}`"
  else if sfn.isConstOf ``Trjitt.Sbpf.GuestMem.store && sargs.size == 4 then
    let memExpr := sargs[0]!
    let w ← extractMemWidth sargs[1]!
    let addrExpr := sargs[2]!
    let valExpr := sargs[3]!
    expectLiveMemTok env liveGen memExpr
    let (baseExpr, memOff) ← splitMemAddrOffset addrExpr
    reflectU64 baseExpr env liveGen curTok fun addrArg tok1 =>
      reflectU64 valExpr env liveGen tok1 fun valArg tok2 => do
        let tokOut ← freshVar
        let nextGen := liveGen + 1
        let someLam := someLam.consumeMData
        match someLam with
        | .lam mName mDom mBody mBi =>
          withLocalDecl mName mBi mDom fun mfvar => do
            -- Old memory fvar stays at stale `liveGen` (cannot be reused!); new fvar owns `nextGen`.
            let env' := env.insert mfvar.fvarId! (.memVar nextGen)
            let bodyCode ← reflectTail retKind (mBody.instantiate1 mfvar) env' nextGen tokOut
            return .letMemStore ⟨tokOut, .one⟩ w addrArg memOff valArg (.var tok2) bodyCode
        | _ =>
          throwError m!"#trjitt_reflect_def: expected lambda after `GuestMem.store`, got `{someLam}`"
  else
    throwError m!"#trjitt_reflect_def: unsupported `Option` scrutinee `{scrut}` (expected `GuestMem.load` or `GuestMem.store`)"

/-- Reflect a tail-position function body producing `retKind`. -/
private partial def reflectTail (retKind : RetKind) (e : Expr) (env : FVarMap)
    (liveGen curTok : Nat) : ReflectM LcnfCode := do
  let e ← unfoldMatcherIfNeeded e
  match e with
  | .letE name ty val body _ =>
    reflectLet name ty val body env liveGen curTok (fun env' gen' tok' body' =>
      reflectTail retKind body' env' gen' tok')
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env liveGen curTok (fun env' gen' tok' body' =>
      reflectTail retKind body' env' gen' tok')
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn.constName? with
    | some ``ite =>
      if args.size == 5 then
        reflectPropBranch args[1]! env liveGen curTok
          (fun tokT => reflectTail retKind args[3]! env liveGen tokT)
          (fun tokF => reflectTail retKind args[4]! env liveGen tokF)
      else throwError m!"#trjitt_reflect_def: unexpected `ite` arity in `{e}`"
    | some ``dite =>
      if args.size == 5 then
        reflectPropBranch args[1]! env liveGen curTok
          (fun tokT => reflectErasedProofLam args[3]! env tokT fun envT tokT' eT =>
            reflectTail retKind eT envT liveGen tokT')
          (fun tokF => reflectErasedProofLam args[4]! env tokF fun envF tokF' eF =>
            reflectTail retKind eF envF liveGen tokF')
      else throwError m!"#trjitt_reflect_def: unexpected `dite` arity in `{e}`"
    | some ``cond =>
      if args.size == 4 then
        reflectBoolBranch args[1]! env liveGen curTok
          (fun tokT => reflectTail retKind args[2]! env liveGen tokT)
          (fun tokF => reflectTail retKind args[3]! env liveGen tokF)
      else throwError m!"#trjitt_reflect_def: unexpected `cond` arity in `{e}`"
    | some ``Bool.casesOn =>
      if args.size == 4 then
        reflectBoolBranch args[1]! env liveGen curTok
          (fun tokT => reflectTail retKind args[3]! env liveGen tokT)
          (fun tokF => reflectTail retKind args[2]! env liveGen tokF)
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.casesOn` arity in `{e}`"
    | some ``Option.casesOn =>
      -- `Option.casesOn α motive scrut noneArm someLam`
      if args.size == 5 then
        reflectMemOpBind retKind args[2]! (some args[3]!) args[4]! env liveGen curTok
      else throwError m!"#trjitt_reflect_def: unexpected `Option.casesOn` arity in `{e}`"
    | some ``Bind.bind =>
      -- `Bind.bind m inst α β scrut someLam`
      if args.size == 6 then
        reflectMemOpBind retKind args[4]! none args[5]! env liveGen curTok
      else throwError m!"#trjitt_reflect_def: unexpected `Bind.bind` arity in `{e}`"
    | some ``Option.bind =>
      -- `Option.bind α β scrut someLam`
      if args.size == 4 then
        reflectMemOpBind retKind args[2]! none args[3]! env liveGen curTok
      else throwError m!"#trjitt_reflect_def: unexpected `Option.bind` arity in `{e}`"
    | _ =>
      match retKind with
      | .u64 =>
        reflectU64 e env liveGen curTok fun rv tok => return .ret rv (.var tok)
      | .optionU64 =>
        match fn.constName? with
        | some ``Option.some =>
          if args.size == 2 then
            reflectU64 args[1]! env liveGen curTok fun rv tok => return .ret rv (.var tok)
          else throwError m!"#trjitt_reflect_def: unexpected `Option.some` arity in `{e}`"
        | some ``Pure.pure =>
          if args.size == 4 then
            reflectU64 args[3]! env liveGen curTok fun rv tok => return .ret rv (.var tok)
          else throwError m!"#trjitt_reflect_def: unexpected `Pure.pure` arity in `{e}`"
        | some ``Option.none =>
          let st ← get
          return .abortWith st.abortErrCode (.var curTok)
        | _ =>
          throwError m!"#trjitt_reflect_def: unsupported `Option UInt64` tail expression `{e}`"
      | .optionState =>
        match fn.constName? with
        | some ``Option.some =>
          if args.size == 2 then
            let pairE := args[1]!.consumeMData
            if pairE.getAppFn.isConstOf ``Prod.mk && pairE.getAppArgs.size == 4 then
              let valE := pairE.getAppArgs[2]!
              let memE := pairE.getAppArgs[3]!
              expectLiveMemTok env liveGen memE
              reflectU64 valE env liveGen curTok fun rv tok => return .ret rv (.var tok)
            else throwError m!"#trjitt_reflect_def: expected `some (val, mem)`, got `{e}`"
          else throwError m!"#trjitt_reflect_def: unexpected `Option.some` arity in `{e}`"
        | some ``Pure.pure =>
          if args.size == 4 then
            let pairE := args[3]!.consumeMData
            if pairE.getAppFn.isConstOf ``Prod.mk && pairE.getAppArgs.size == 4 then
              let valE := pairE.getAppArgs[2]!
              let memE := pairE.getAppArgs[3]!
              expectLiveMemTok env liveGen memE
              reflectU64 valE env liveGen curTok fun rv tok => return .ret rv (.var tok)
            else throwError m!"#trjitt_reflect_def: expected `pure (val, mem)`, got `{e}`"
          else throwError m!"#trjitt_reflect_def: unexpected `Pure.pure` arity in `{e}`"
        | some ``Option.none =>
          modify fun st => { st with hasExplicitNone := true }
          let st ← get
          return .abortWith st.abortErrCode (.var curTok)
        | _ =>
          throwError m!"#trjitt_reflect_def: unsupported `Option (UInt64 × GuestMem)` tail expression `{e}`"
      | .lcnfOutcome =>
        match fn.constName? with
        | some ``Trjitt.Lcnf.LcnfOutcome.ok =>
          if args.size == 2 then
            expectLiveMemTok env liveGen args[1]!
            reflectU64 args[0]! env liveGen curTok fun rv tok => return .ret rv (.var tok)
          else throwError m!"#trjitt_reflect_def: unexpected `LcnfOutcome.ok` arity in `{e}`"
        | some ``Trjitt.Lcnf.LcnfOutcome.abort =>
          if args.size == 2 then
            let some errCode := extractU64Lit? args[0]!
              | throwError m!"#trjitt_reflect_def: `LcnfOutcome.abort` error code must be a `UInt64` literal, got `{args[0]!}`"
            expectLiveMemTok env liveGen args[1]!
            return .abortWith errCode (.var curTok)
          else throwError m!"#trjitt_reflect_def: unexpected `LcnfOutcome.abort` arity in `{e}`"
        | some ``Trjitt.Lcnf.LcnfOutcome.trap =>
          if args.size == 1 then
            let codeE := args[0]!.consumeMData
            if codeE.isConstOf ``Trjitt.Sbpf.ExitCode.divByZeroOrOverflow then
              -- Emit an explicit trapping checked division by zero while consuming linear `curTok` cleanly.
              let tmpId ← freshVar
              return .letVal ⟨tmpId, .many⟩ (.primOp .udiv64Checked (.litU64 0) (.litU64 0))
                (.ret (.var tmpId) (.var curTok))
            else
              throwError m!"#trjitt_reflect_def: explicit `LcnfOutcome.trap` only supports `.divByZeroOrOverflow` in tail position (memory `.trap .accessViolation` must arise from `GuestMem.load`/`store`), got `{e}`"
          else throwError m!"#trjitt_reflect_def: unexpected `LcnfOutcome.trap` arity in `{e}`"
        | _ =>
          throwError m!"#trjitt_reflect_def: unsupported `LcnfOutcome` tail expression `{e}`"
end

/-! ### 4. Top-Level Function Inspection & `#trjitt_reflect_def` Command Elaborator -/

private structure ReflectedParamInfo where
  userName : Name
  qty      : LcnfQty
  lcnfId   : Nat
  typeExpr : Expr

private structure ReflectResult where
  lcnfFun         : LcnfFun
  retKind         : RetKind
  origParams      : List ReflectedParamInfo
  hasMemParam     : Bool
  hasExplicitNone : Bool
  abortErrCode    : UInt64
  minFuel         : Nat

private def collectParams (fnName : Name) (xs : Array Expr) :
    ReflectM (Array LcnfParam × List ReflectedParamInfo × FVarMap × Option Nat) := do
  let mut lcnfParams : Array LcnfParam := #[]
  let mut origParams : Array ReflectedParamInfo := #[]
  let mut fvarMap : FVarMap := {}
  let mut memTokOpt : Option Nat := none
  for x in xs do
    let decl ← x.fvarId!.getDecl
    let pid ← freshVar
    if ← Meta.isProp decl.type then
      lcnfParams := lcnfParams.push (LcnfParam.mk pid .zero)
      origParams := origParams.push (ReflectedParamInfo.mk decl.userName .zero pid decl.type)
      fvarMap := fvarMap.insert x.fvarId! .erased
    else if ← isUInt64Type decl.type then
      lcnfParams := lcnfParams.push (LcnfParam.mk pid .many)
      origParams := origParams.push (ReflectedParamInfo.mk decl.userName .many pid decl.type)
      fvarMap := fvarMap.insert x.fvarId! (.scalar (.var pid))
    else if ← isGuestMemType decl.type then
      if memTokOpt.isSome then
        throwError m!"#trjitt_reflect_def: `{fnName}` has multiple `GuestMem` parameters; expected at most one linear token"
      lcnfParams := lcnfParams.push (LcnfParam.mk pid .one)
      origParams := origParams.push (ReflectedParamInfo.mk decl.userName .one pid decl.type)
      fvarMap := fvarMap.insert x.fvarId! (.memVar 0)
      memTokOpt := some pid
    else
      throwError m!"#trjitt_reflect_def: unsupported parameter `{decl.userName} : {decl.type}` in `{fnName}` (expected `UInt64`, `GuestMem`, or `Prop`)"
  return (lcnfParams, origParams.toList, fvarMap, memTokOpt)

private def reflectDefinition (fnName : Name) (targetStr : String) : MetaM ReflectResult := do
  let env ← getEnv
  let some cinfo := env.find? fnName
    | throwError m!"#trjitt_reflect_def: declaration `{fnName}` not found in environment"
  let .defnInfo dval := cinfo
    | throwError m!"#trjitt_reflect_def: `{fnName}` is not a `def` (`ConstantInfo.defnInfo`)"
  if !dval.levelParams.isEmpty then
    throwError m!"#trjitt_reflect_def: universe-polymorphic definitions are not supported (`{fnName}`)"
  lambdaTelescope dval.value fun xs body => do
    let retTy ← inferType body
    let retKind ← classifyRetType retTy
    let initState : ReflectState := {}
    let ((lcnfParams, origParams, fvarMap, memTokOpt), st1) ←
      (collectParams fnName xs).run initState
    let ((finalParams, curTok, hasMemParam), st2) ←
      (do
        match memTokOpt with
        | some tid => return (lcnfParams.toList, tid, true)
        | none =>
          let tid ← freshVar
          return ((lcnfParams.push (LcnfParam.mk tid .one)).toList, tid, false) : ReflectM (List LcnfParam × Nat × Bool)
      ).run st1
    let (bodyCode, st3) ← (reflectTail retKind body fvarMap 0 curTok).run st2
    let lcnfFun : LcnfFun := { name := targetStr, params := finalParams, body := bodyCode }
    let minFuel := codeFuelBound bodyCode + 4
    return {
      lcnfFun, retKind, origParams, hasMemParam,
      hasExplicitNone := st3.hasExplicitNone,
      abortErrCode := st3.abortErrCode,
      minFuel
    }

syntax "trjitt_reflect_split_close" : tactic
macro_rules
  | `(tactic| trjitt_reflect_split_close) =>
    `(tactic| (
      first
      | done
      | rfl
      | trivial
      | exact ⟨rfl, rfl⟩
      | (simp only [Trjitt.Lcnf.ReflectDef.LcnfMatchesOptionState]; first | rfl | trivial | exact ⟨rfl, rfl⟩)
      | (split <;> (try simp only [*,
          Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
          Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set_apply, Trjitt.Lcnf.LcnfEnv.empty_apply,
          Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
          Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome,
          Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome,
          Trjitt.Lcnf.ReflectDef.effMemAddr_zero, Trjitt.Lcnf.ReflectDef.reduceEffMemAddr,
          Trjitt.Lcnf.ReflectDef.uint64_shl_mask63,
          Trjitt.Lcnf.ReflectDef.uint64_shr_mask63,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_eq,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_ne,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_lt,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_le,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_gt,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_ge,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_set,
          Trjitt.Lcnf.ReflectDef.evalJcc64_ne_bool01,
          Trjitt.Lcnf.ReflectDef.evalJcc64_eq_bool01,
          Trjitt.Lcnf.ReflectDef.if_xor1_bool01,
          Trjitt.Lcnf.ReflectDef.if_xor1_prop01,
          Trjitt.Lcnf.ReflectDef.if_bool_not,
          Trjitt.Lcnf.ReflectDef.if_beq_u64_true,
          Trjitt.Lcnf.ReflectDef.if_bne_u64_true,
          Trjitt.Lcnf.ReflectDef.cond_eq_ite_bool,
          Trjitt.Lcnf.ReflectDef.if_not_prop_eq,
          Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
          Option.bind_eq_bind, Option.bind, Pure.pure, Bind.bind,
          decide_eq_true, decide_eq_false, Bool.or_false, Bool.false_or,
          Bool.or_true, Bool.true_or, Bool.and_false, Bool.false_and,
          Bool.and_true, Bool.true_and, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, Nat.reduceBEq]) <;>
          all_goals trjitt_reflect_split_close)
    ))

syntax "trjitt_reflect_ne_oof_close" : tactic
macro_rules
  | `(tactic| trjitt_reflect_ne_oof_close) =>
    `(tactic| (
      first
      | done
      | (intro h; cases h)
      | (split <;> (try simp only [*,
          Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
          Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set_apply, Trjitt.Lcnf.LcnfEnv.empty_apply,
          Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
          Trjitt.Lcnf.ReflectDef.effMemAddr_zero, Trjitt.Lcnf.ReflectDef.reduceEffMemAddr, Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
          Bool.or_false, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]) <;>
          all_goals trjitt_reflect_ne_oof_close)
    ))

/-- Kernel-checked bridge tactic closing `evalLcnfFun <minFuel> <target> [args...] mem = ...`
    using ONLY standard kernel reduction + curated arithmetic/comparison bridge lemmas
    (`0 sorry`, `0 bv_decide`, `0 native_decide`). -/
macro "trjitt_reflect_close_bridge " targetId:ident fnId:ident : tactic =>
  `(tactic| (
      unfold $targetId $fnId
      simp only [
        Trjitt.Lcnf.evalLcnfFun, Trjitt.Lcnf.evalLcnfFunWithGhost,
        Trjitt.Lcnf.initFunEnv, Trjitt.Lcnf.initFunEnvWithGhost, Trjitt.Lcnf.initFunEnvAux,
        Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
        Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set_apply, Trjitt.Lcnf.LcnfEnv.empty_apply,
        Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
        Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome,
        Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome,
        Trjitt.Lcnf.ReflectDef.effMemAddr_zero, Trjitt.Lcnf.ReflectDef.reduceEffMemAddr,
        Trjitt.Lcnf.ReflectDef.uint64_shl_mask63,
        Trjitt.Lcnf.ReflectDef.uint64_shr_mask63,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_eq,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_ne,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_lt,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_le,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_gt,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_ge,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_set,
        Trjitt.Lcnf.ReflectDef.evalJcc64_ne_bool01,
        Trjitt.Lcnf.ReflectDef.evalJcc64_eq_bool01,
        Trjitt.Lcnf.ReflectDef.if_xor1_bool01,
        Trjitt.Lcnf.ReflectDef.if_xor1_prop01,
        Trjitt.Lcnf.ReflectDef.if_bool_not,
        Trjitt.Lcnf.ReflectDef.if_beq_u64_true,
        Trjitt.Lcnf.ReflectDef.if_bne_u64_true,
        Trjitt.Lcnf.ReflectDef.cond_eq_ite_bool,
        Trjitt.Lcnf.ReflectDef.if_not_prop_eq,
        Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
        Option.bind_eq_bind, Option.bind, Pure.pure, Bind.bind,
        decide_eq_true, decide_eq_false, Bool.or_false, Bool.false_or,
        Bool.or_true, Bool.true_or, Bool.and_false, Bool.false_and,
        Bool.and_true, Bool.true_and, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, Nat.reduceBEq]
      all_goals trjitt_reflect_split_close
    ))

private def buildPiType (params : List (Ident × Term)) (body : Term) : CommandElabM Term := do
  params.foldrM (fun (id, ty) acc => `(∀ ($id : $ty), $acc)) body

/-- Elaboration-time command reflecting a real Lean 4 function `<leanFnIdent>` into a
    Quantitative `SolanaM` LCNF definition `<targetLcnfName>` AND automatically elaborating
    and kernel-typechecking its QTT linearity check (`<target>_qtt_linear`), universal
    semantics tie-back (`<target>_eq_lean_def`), and erased/imperative composition
    (`<target>_erased_and_imp_eq_lean_def`). -/
elab "#trjitt_reflect_def " fnIdent:ident " as " targetIdent:ident : command => do
  let fnName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo fnIdent
  let targetShortName := targetIdent.getId
  let res ← liftTermElabM <| reflectDefinition fnName targetShortName.toString
  -- 1. Emit `def <targetIdent> : Trjitt.Lcnf.LcnfFun := ...`
  let funTerm ← funToTerm res.lcnfFun
  let defCmd ← `(command| def $targetIdent : Trjitt.Lcnf.LcnfFun := $funTerm)
  elabCommand defCmd
  -- 2. Emit `theorem <target>_qtt_linear : checkQttLinearFun <target> = true := by decide`
  let qttId := mkIdent (targetShortName.appendAfter "_qtt_linear")
  let qttCmd ← `(command|
    theorem $qttId : Trjitt.Lcnf.checkQttLinearFun $targetIdent = true := by decide)
  elabCommand qttCmd
  -- 3. Construct universally quantified parameter list & call terms for `<target>_eq_lean_def`
  let fnGlobalId := mkIdent fnName
  let binderTypes ← liftTermElabM do
    let some (.defnInfo dval) := (← getEnv).find? fnName | throwError "unreachable"
    lambdaTelescope dval.value fun xs _ => do
      let mut out : Array (Name × LcnfQty × Term) := #[]
      for (x, pinfo) in xs.toList.zip res.origParams do
        let decl ← x.fvarId!.getDecl
        let tyTerm ← PrettyPrinter.delab decl.type
        out := out.push (pinfo.userName, pinfo.qty, tyTerm)
      return out
  let mut piParams : Array (Ident × Term) := #[]
  let mut allIntroIds : Array Ident := #[]
  let mut fnArgs : Array Term := #[]
  let mut manyArgs : Array Term := #[]
  let mut memIdentOpt : Option Ident := none
  let mut idx : Nat := 0
  for (uName, qty, tyTerm) in binderTypes do
    let cleanName :=
      if uName.isAnonymous || uName.hasMacroScopes then
        Name.mkSimple s!"arg{idx}"
      else
        uName
    let pid := mkIdent cleanName
    piParams := piParams.push (pid, tyTerm)
    allIntroIds := allIntroIds.push pid
    fnArgs := fnArgs.push pid
    if qty == .many then
      manyArgs := manyArgs.push pid
    if qty == .one then
      memIdentOpt := some pid
    idx := idx + 1
  let memId ←
    match memIdentOpt with
    | some mid => pure mid
    | none =>
      let mid := mkIdent `mem
      let memTy ← `(Trjitt.Sbpf.GuestMem)
      piParams := piParams.push (mid, memTy)
      allIntroIds := allIntroIds.push mid
      pure mid
  let fuelId := mkIdent `fuel
  let hFuelId := mkIdent `hFuel
  let minFuelTerm := natToTerm res.minFuel
  let natTy ← `(Nat)
  let hFuelTy ← `($minFuelTerm ≤ $fuelId)
  piParams := piParams.push (fuelId, natTy) |>.push (hFuelId, hFuelTy)
  let piParamsList := piParams.toList
  allIntroIds := allIntroIds.push fuelId |>.push hFuelId
  let allCallTerms : Array Term := allIntroIds.map fun id => id
  let manyListTerm ← listToTerm manyArgs.toList
  let fnCallTerm : Term := Syntax.mkApp fnGlobalId fnArgs
  let eqId := mkIdent (targetShortName.appendAfter "_eq_lean_def")
  let eqCallTerm : Term := Syntax.mkApp eqId allCallTerms
  let impId := mkIdent (targetShortName.appendAfter "_erased_and_imp_eq_lean_def")
  match res.retKind with
  | .u64 =>
    let eqBody ← `(Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId =
      Trjitt.Lcnf.LcnfOutcome.ok $fnCallTerm $memId)
    let eqType ← buildPiType piParamsList eqBody
    let eqCmd ← `(command|
      theorem $eqId : $eqType := by
        intro $allIntroIds*
        apply Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono (fuel := $minFuelTerm) _ (by simp) $hFuelId
        trjitt_reflect_close_bridge $targetIdent $fnGlobalId)
    elabCommand eqCmd
    let impBody ← `(
      Trjitt.Lcnf.evalLcnfFun $fuelId (Trjitt.Lcnf.eraseZeroQtyFun $targetIdent) $manyListTerm $memId =
        Trjitt.Lcnf.LcnfOutcome.ok $fnCallTerm $memId ∧
      Trjitt.Lcnf.evalLcnfImpFun $fuelId $targetIdent $manyListTerm $memId =
        Trjitt.Lcnf.LcnfOutcome.ok $fnCallTerm $memId)
    let impType ← buildPiType piParamsList impBody
    let impCmd ← `(command|
      theorem $impId : $impType := by
        intro $allIntroIds*
        have hbase := $eqCallTerm
        constructor
        · exact Trjitt.Lcnf.lcnf_zero_erasure_fun_sound $targetIdent $qttId $fuelId $manyListTerm $memId
            (fun _ => some .erased) _ hbase (by simp)
        · rw [← Trjitt.Lcnf.checkLinearToken_fun_sound_default $targetIdent $qttId $fuelId $manyListTerm $memId]
          exact hbase)
    elabCommand impCmd
  | .optionU64 =>
    let errTerm ← u64ToTerm res.abortErrCode
    let eqBody ← `(Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId =
      Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome $errTerm $memId $fnCallTerm)
    let eqType ← buildPiType piParamsList eqBody
    let eqCmd ← `(command|
      theorem $eqId : $eqType := by
        intro $allIntroIds*
        apply Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono (fuel := $minFuelTerm) _
          (Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome_ne_outOfFuel _ _ _) $hFuelId
        trjitt_reflect_close_bridge $targetIdent $fnGlobalId)
    elabCommand eqCmd
    let impBody ← `(
      Trjitt.Lcnf.evalLcnfFun $fuelId (Trjitt.Lcnf.eraseZeroQtyFun $targetIdent) $manyListTerm $memId =
        Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome $errTerm $memId $fnCallTerm ∧
      Trjitt.Lcnf.evalLcnfImpFun $fuelId $targetIdent $manyListTerm $memId =
        Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome $errTerm $memId $fnCallTerm)
    let impType ← buildPiType piParamsList impBody
    let impCmd ← `(command|
      theorem $impId : $impType := by
        intro $allIntroIds*
        have hbase := $eqCallTerm
        constructor
        · exact Trjitt.Lcnf.lcnf_zero_erasure_fun_sound $targetIdent $qttId $fuelId $manyListTerm $memId
            (fun _ => some .erased) _ hbase (Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome_ne_outOfFuel _ _ _)
        · rw [← Trjitt.Lcnf.checkLinearToken_fun_sound_default $targetIdent $qttId $fuelId $manyListTerm $memId]
          exact hbase)
    elabCommand impCmd
  | .optionState =>
    if !res.hasExplicitNone then
      let eqBody ← `(Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId =
        Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome $fnCallTerm)
      let eqType ← buildPiType piParamsList eqBody
      let eqCmd ← `(command|
        theorem $eqId : $eqType := by
          intro $allIntroIds*
          apply Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono (fuel := $minFuelTerm) _
            (Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome_ne_outOfFuel _) $hFuelId
          trjitt_reflect_close_bridge $targetIdent $fnGlobalId)
      elabCommand eqCmd
      let impBody ← `(
        Trjitt.Lcnf.evalLcnfFun $fuelId (Trjitt.Lcnf.eraseZeroQtyFun $targetIdent) $manyListTerm $memId =
          Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome $fnCallTerm ∧
        Trjitt.Lcnf.evalLcnfImpFun $fuelId $targetIdent $manyListTerm $memId =
          Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome $fnCallTerm)
      let impType ← buildPiType piParamsList impBody
      let impCmd ← `(command|
        theorem $impId : $impType := by
          intro $allIntroIds*
          have hbase := $eqCallTerm
          constructor
          · exact Trjitt.Lcnf.lcnf_zero_erasure_fun_sound $targetIdent $qttId $fuelId $manyListTerm $memId
              (fun _ => some .erased) _ hbase (Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome_ne_outOfFuel _)
          · rw [← Trjitt.Lcnf.checkLinearToken_fun_sound_default $targetIdent $qttId $fuelId $manyListTerm $memId]
            exact hbase)
      elabCommand impCmd
    else
      let errTerm ← u64ToTerm res.abortErrCode
      let eqBody ← `(Trjitt.Lcnf.ReflectDef.LcnfMatchesOptionState $errTerm
        (Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId) $fnCallTerm)
      let eqType ← buildPiType piParamsList eqBody
      let eqCmd ← `(command|
        theorem $eqId : $eqType := by
          intro $allIntroIds*
          have hbase : Trjitt.Lcnf.ReflectDef.LcnfMatchesOptionState $errTerm
              (Trjitt.Lcnf.evalLcnfFun $minFuelTerm $targetIdent $manyListTerm $memId) $fnCallTerm := by
            trjitt_reflect_close_bridge $targetIdent $fnGlobalId
          have hne := Trjitt.Lcnf.ReflectDef.lcnfMatchesOptionState_ne_outOfFuel hbase
          rw [Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono rfl hne $hFuelId]
          exact hbase)
      elabCommand eqCmd
      let impBody ← `(
        Trjitt.Lcnf.ReflectDef.LcnfMatchesOptionState $errTerm
          (Trjitt.Lcnf.evalLcnfFun $fuelId (Trjitt.Lcnf.eraseZeroQtyFun $targetIdent) $manyListTerm $memId)
          $fnCallTerm ∧
        Trjitt.Lcnf.ReflectDef.LcnfMatchesOptionState $errTerm
          (Trjitt.Lcnf.evalLcnfImpFun $fuelId $targetIdent $manyListTerm $memId)
          $fnCallTerm)
      let impType ← buildPiType piParamsList impBody
      let impCmd ← `(command|
        theorem $impId : $impType := by
          intro $allIntroIds*
          have hbase := $eqCallTerm
          have hne := Trjitt.Lcnf.ReflectDef.lcnfMatchesOptionState_ne_outOfFuel hbase
          constructor
          · rw [Trjitt.Lcnf.lcnf_zero_erasure_fun_sound $targetIdent $qttId $fuelId $manyListTerm $memId
              (fun _ => some .erased) _ rfl hne]
            exact hbase
          · rw [← Trjitt.Lcnf.checkLinearToken_fun_sound_default $targetIdent $qttId $fuelId $manyListTerm $memId]
            exact hbase)
      elabCommand impCmd
  | .lcnfOutcome =>
    let eqBody ← `(Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId = $fnCallTerm)
    let eqType ← buildPiType piParamsList eqBody
    let eqCmd ← `(command|
      theorem $eqId : $eqType := by
        intro $allIntroIds*
        have hbase : Trjitt.Lcnf.evalLcnfFun $minFuelTerm $targetIdent $manyListTerm $memId = $fnCallTerm := by
          trjitt_reflect_close_bridge $targetIdent $fnGlobalId
        have hne : $fnCallTerm ≠ Trjitt.Lcnf.LcnfOutcome.outOfFuel := by
          unfold $fnGlobalId
          trjitt_reflect_ne_oof_close
        exact Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono hbase hne $hFuelId)
    elabCommand eqCmd
    let impBody ← `(
      Trjitt.Lcnf.evalLcnfFun $fuelId (Trjitt.Lcnf.eraseZeroQtyFun $targetIdent) $manyListTerm $memId =
        $fnCallTerm ∧
      Trjitt.Lcnf.evalLcnfImpFun $fuelId $targetIdent $manyListTerm $memId =
        $fnCallTerm)
    let impType ← buildPiType piParamsList impBody
    let impCmd ← `(command|
      theorem $impId : $impType := by
        intro $allIntroIds*
        have hbase := $eqCallTerm
        have hne : $fnCallTerm ≠ Trjitt.Lcnf.LcnfOutcome.outOfFuel := by
          unfold $fnGlobalId
          trjitt_reflect_ne_oof_close
        constructor
        · exact Trjitt.Lcnf.lcnf_zero_erasure_fun_sound $targetIdent $qttId $fuelId $manyListTerm $memId
            (fun _ => some .erased) _ hbase hne
        · rw [← Trjitt.Lcnf.checkLinearToken_fun_sound_default $targetIdent $qttId $fuelId $manyListTerm $memId]
          exact hbase)
    elabCommand impCmd
  let zeroCount := (res.lcnfFun.params.filter (fun p => p.qty == .zero)).length
  let manyCount := (res.lcnfFun.params.filter (fun p => p.qty == .many)).length
  logInfo m!"[ReflectDef OK] `{fnName}` → `{targetShortName}` (params: {manyCount}×many, {zeroCount}×zero erased Prop, 1×one linear GuestMem; minFuel={res.minFuel}; kernel-verified `{targetShortName}_qtt_linear`, `{targetShortName}_eq_lean_def`, `{targetShortName}_erased_and_imp_eq_lean_def`)"

/-! ### 5. Live Demonstrations (Kernel-Verified & `#trjitt_verify_axioms`-Gated) -/

/-- **Live Demo 1 (Pure Vault Contract with Erased `Sort 0` `Prop` Hypothesis `_hCap`):**
    Real Lean 4 contract carrying proof witness `_hCap : amt ≤ cap`, performing overflow-checked
    addition and ceiling validation. `#trjitt_reflect_def` erases `_hCap` to `LcnfQty.zero`
    and synthesizes a linear `GuestMem` token. -/
def checkedVaultDeposit (bal amt cap : UInt64) (_hCap : amt ≤ cap) : Option UInt64 :=
  let next := bal + amt
  if next < bal then
    none
  else if cap < next then
    none
  else
    some next

#trjitt_reflect_def checkedVaultDeposit as checkedVaultDepositLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedVaultDepositLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedVaultDepositLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedVaultDepositLcnf_erased_and_imp_eq_lean_def

/-- **Live Demo 2 (Full 64-bit Arithmetic, Bitwise, Shift, `cond`, Non-Tail `ite` Join Point,
    and Erased `Prop` Hypothesis):**
    Exercises `+`, `-`, `*`, `&&&`, `|||`, `^^^`, `<<<`, `>>>`, `==`, `≤`, `let`, `cond`,
    and non-tail `ite` (lowered via `jpDecl`) with an erased `Prop` precondition `_hNz`. -/
def bitwiseMixContract (x y shift : UInt64) (_hNz : x ≠ 0) : UInt64 :=
  let _hSelf : x = x := rfl
  let lo := (x &&& 0xFFFF) ||| (y <<< shift)
  let hi := (y >>> shift) ^^^ (x * 3 - 1)
  let adj := if lo ≤ hi then hi - lo else lo - hi
  cond (adj == 0) (lo + 1) (adj + (hi &&& 7))

#trjitt_reflect_def bitwiseMixContract as bitwiseMixContractLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitwiseMixContractLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitwiseMixContractLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitwiseMixContractLcnf_erased_and_imp_eq_lean_def

/-- **Live Demo 3 (Stateful `GuestMem.load` + `GuestMem.store` Contract with `do` Notation
    and Erased `Prop` Precondition `_hPos`):**
    Reads an 8-byte account balance from `GuestMem`, adds `amt`, stores the updated balance
    back to `GuestMem`, and returns `(newBal, mem')`. -/
def vaultMemDeposit (addr amt : UInt64) (_hPos : 0 < amt) (mem : GuestMem) :
    Option (UInt64 × GuestMem) := do
  let cur ← mem.load .b8 addr
  let next := cur + amt
  let mem' ← mem.store .b8 addr next
  pure (next, mem')

#trjitt_reflect_def vaultMemDeposit as vaultMemDepositLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.vaultMemDepositLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.vaultMemDepositLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.vaultMemDepositLcnf_erased_and_imp_eq_lean_def

/-- **Live Demo 4 (Full Guarded Stateful `LcnfOutcome` Vault Deposit via `match`):**
    Combines `GuestMem.load`, 64-bit overflow check (`abort 1`), cap check (`abort 2`),
    `GuestMem.store`, and erased `Prop` precondition `_hCap : amt ≤ cap`, producing a direct
    1:1 `evalLcnfFun ... = checkedVaultMemDeposit ...` theorem! -/
def checkedVaultMemDeposit (addr amt cap : UInt64) (_hCap : amt ≤ cap) (mem : GuestMem) :
    LcnfOutcome :=
  match mem.load .b8 addr with
  | none => .trap .accessViolation
  | some cur =>
    let next := cur + amt
    if next < cur then
      .abort 1 mem
    else if cap < next then
      .abort 2 mem
    else
      match mem.store .b8 addr next with
      | none => .trap .accessViolation
      | some mem' => .ok next mem'

#trjitt_reflect_def checkedVaultMemDeposit as checkedVaultMemDepositLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedVaultMemDepositLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedVaultMemDepositLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedVaultMemDepositLcnf_erased_and_imp_eq_lean_def

/-- **Live Demo 5 (Stateful `Option (UInt64 × GuestMem)` with Explicit `none` Guard,
    Immutable `fvarMap` on `GuestMem.load`, and Non-Collapsing `LcnfMatchesOptionState`):**
    Exercises `LcnfMatchesOptionState` (preserving `.trap .accessViolation` vs `.abort 1` vs
    `.typeError` / `.outOfFuel` without collapsing traps to `none`). -/
def guardedOptMemDeposit (addr amt cap : UInt64) (_hCap : amt ≤ cap) (mem : GuestMem) :
    Option (UInt64 × GuestMem) := do
  let cur ← mem.load .b8 addr
  let next := cur + amt
  if next < cur || cap < next then
    none
  else
    let mem' ← mem.store .b8 addr next
    pure (next, mem')

#trjitt_reflect_def guardedOptMemDeposit as guardedOptMemDepositLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.guardedOptMemDepositLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.guardedOptMemDepositLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.guardedOptMemDepositLcnf_erased_and_imp_eq_lean_def

/-- **Live Demo 6 (Explicit `.trap .divByZeroOrOverflow` in `LcnfOutcome`):**
    Verifies `.trap` tail reflection preserves exact `.trap .divByZeroOrOverflow` without
    collapsing to `none` or `.abort`. -/
def checkedNonZeroDivTrap (x : UInt64) (mem : GuestMem) : LcnfOutcome :=
  if x == 0 then .trap .divByZeroOrOverflow
  else .ok (x + 1) mem

#trjitt_reflect_def checkedNonZeroDivTrap as checkedNonZeroDivTrapLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedNonZeroDivTrapLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedNonZeroDivTrapLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedNonZeroDivTrapLcnf_erased_and_imp_eq_lean_def

/-- **Live Demo 7 (Bitwise `.set` Mask Test Reflected as Canonical `{0, 1}` Bool Scalar):**
    Verifies `(x &&& mask) != 0` lowers via `and64` + `cmpNe 0` (NOT raw `and64`) so
    negation (`!hit` → `xor 1`) stays exact even when `x &&& mask > 1` (e.g. `4`). -/
def bitmaskFlagContract (x mask : UInt64) : UInt64 :=
  let hit := (x &&& mask) != 0
  cond (!hit) (x + 1) (x + 2)

#trjitt_reflect_def bitmaskFlagContract as bitmaskFlagContractLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitmaskFlagContractLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitmaskFlagContractLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitmaskFlagContractLcnf_erased_and_imp_eq_lean_def

/-- **Live Demo 8 (Non-Zero Signed 16-Bit Memory Offsets in `GuestMem.load`/`GuestMem.store`):**
    Exercises positive (`addr + 8`) and negative (`addr - 8`) signed `Int16` displacements
    reflected directly into `.letMemLoad` / `.letMemStore` offset fields (never hardcoded to `0`!),
    with kernel-verified bridge equivalence via `reduceEffMemAddr`. -/
def offsetVaultTransfer (addr amt : UInt64) (_hPos : 0 < amt) (mem : GuestMem) :
    LcnfOutcome :=
  match mem.load .b8 (addr - 8) with
  | none => .trap .accessViolation
  | some srcBal =>
    if srcBal < amt then
      .abort 10 mem
    else
      match mem.load .b8 (addr + 8) with
      | none => .trap .accessViolation
      | some dstBal =>
        match mem.store .b8 (addr - 8) (srcBal - amt) with
        | none => .trap .accessViolation
        | some mem1 =>
          match mem1.store .b8 (addr + 8) (dstBal + amt) with
          | none => .trap .accessViolation
          | some mem2 => .ok (dstBal + amt) mem2

#trjitt_reflect_def offsetVaultTransfer as offsetVaultTransferLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.offsetVaultTransferLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.offsetVaultTransferLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.offsetVaultTransferLcnf_erased_and_imp_eq_lean_def

mutual
/-- Collect all `Int16` memory displacement offsets emitted by `.letMemLoad` / `.letMemStore`
    nodes in an `LcnfCode` AST in a single `O(N)` `Array.push` pass. -/
private def collectMemOffsetsAux (acc : Array Int16) : LcnfCode → Array Int16
  | .letVal _ _ body => collectMemOffsetsAux acc body
  | .letMemLoad _ _ _ _ off _ body => collectMemOffsetsAux (acc.push off) body
  | .letMemStore _ _ _ off _ _ body => collectMemOffsetsAux (acc.push off) body
  | .assertGuard _ _ _ _ _ body => collectMemOffsetsAux acc body
  | .jpDecl _ _ jpBody body =>
    let acc1 := collectMemOffsetsAux acc jpBody
    collectMemOffsetsAux acc1 body
  | .jpLoop _ _ _ loopBody => collectMemOffsetsAux acc loopBody
  | .ifCond _ _ _ t f =>
    let acc1 := collectMemOffsetsAux acc t
    collectMemOffsetsAux acc1 f
  | .casesTag _ arms defArm =>
    let acc1 := collectMemOffsetsArmsAux acc arms
    collectMemOffsetsAux acc1 defArm
  | .jmp _ _ | .abortWith _ _ | .ret _ _ => acc

private def collectMemOffsetsArmsAux (acc : Array Int16) : List (UInt64 × LcnfCode) → Array Int16
  | [] => acc
  | (_, c) :: rest => collectMemOffsetsArmsAux (collectMemOffsetsAux acc c) rest
end

/-- Witness confirming `offsetVaultTransferLcnf` emits genuine non-zero signed 16-bit offsets
    (`[-8, 8, -8, 8]`) inside its reflected `.letMemLoad` / `.letMemStore` AST! -/
theorem offsetVaultTransferLcnf_uses_nonzero_int16_offsets :
    (collectMemOffsetsAux #[] offsetVaultTransferLcnf.body).toList = [-8, 8, -8, 8] := by
  decide

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.offsetVaultTransferLcnf_uses_nonzero_int16_offsets

/-! ### 6. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness confirming all 4 reflected contracts evaluate cleanly on concrete
    inputs, match their original Lean 4 definitions, and satisfy `checkQttLinearFun = true`. -/
theorem reflectDef_nonVacuous_witness :
    let emptyReg : MemRegion := { vaddr := 0, data := ByteArray.empty, writable := false }
    let inReg : MemRegion := { vaddr := 0x400000000, data := Trjitt.Sbpf.zeroByteArray 16, writable := true }
    let mem0 : GuestMem := { rodata := emptyReg, stack := emptyReg, heap := emptyReg, input := inReg }
    let hCap : (40 : UInt64) ≤ 100 := by decide
    let hNz : (7 : UInt64) ≠ 0 := by decide
    let hPos : (0 : UInt64) < 25 := by decide
    evalLcnfFun 32 checkedVaultDepositLcnf [50, 40, 100] mem0 = .ok 90 mem0 ∧
    evalLcnfFun 32 checkedVaultDepositLcnf [80, 40, 100] mem0 = .abort 1 mem0 ∧
    evalLcnfFun 32 (eraseZeroQtyFun checkedVaultDepositLcnf) [50, 40, 100] mem0 = .ok 90 mem0 ∧
    evalLcnfImpFun 32 checkedVaultDepositLcnf [50, 40, 100] mem0 = .ok 90 mem0 ∧
    evalLcnfFun 32 bitwiseMixContractLcnf [7, 13, 2] mem0 =
      .ok (bitwiseMixContract 7 13 2 hNz) mem0 ∧
    (∃ m1, evalLcnfFun 32 vaultMemDepositLcnf [0x400000000, 25] mem0 = .ok 25 m1 ∧
      m1.load .b8 0x400000000 = some 25) ∧
    (∃ m2, evalLcnfFun 32 checkedVaultMemDepositLcnf [0x400000000, 40, 100] mem0 = .ok 40 m2 ∧
      m2.load .b8 0x400000000 = some 40) ∧
    checkedVaultDeposit 50 40 100 hCap = some 90 ∧
    (vaultMemDeposit 0x400000000 25 hPos mem0).isSome = true := by
  intro emptyReg inReg mem0 hCap hNz hPos
  have h1 := checkedVaultDepositLcnf_eq_lean_def 50 40 100 hCap mem0 32 (by decide)
  have h2 := checkedVaultDepositLcnf_eq_lean_def 80 40 100 hCap mem0 32 (by decide)
  have h3 := checkedVaultDepositLcnf_erased_and_imp_eq_lean_def 50 40 100 hCap mem0 32 (by decide)
  have h4 := bitwiseMixContractLcnf_eq_lean_def 7 13 2 hNz mem0 32 (by decide)
  have h5 := vaultMemDepositLcnf_eq_lean_def 0x400000000 25 hPos mem0 32 (by decide)
  have h6 := checkedVaultMemDepositLcnf_eq_lean_def 0x400000000 40 100 hCap mem0 32 (by decide)
  have hdep1 : checkedVaultDeposit 50 40 100 hCap = some 90 := by decide
  have hdep2 : checkedVaultDeposit 80 40 100 hCap = none := by decide
  have hld0 : mem0.load .b8 0x400000000 = some 0 := by decide
  have hst1 : ∃ m1, mem0.store .b8 0x400000000 25 = some m1 ∧ m1.load .b8 0x400000000 = some 25 := by
    refine ⟨{ mem0 with input := { mem0.input with data := writeBytesLE mem0.input.data 0 .b8 25 } }, ?_, ?_⟩
    · have hoff : mem0.input.offsetOf 0x400000000 8 = some 0 := by decide
      have hst : mem0.stack.offsetOf 0x400000000 8 = none := by decide
      dsimp only [GuestMem.store]
      simp [MemWidth.bytes, hst, hoff, mem0, inReg]
    · decide
  have hst2 : ∃ m2, mem0.store .b8 0x400000000 40 = some m2 ∧ m2.load .b8 0x400000000 = some 40 := by
    refine ⟨{ mem0 with input := { mem0.input with data := writeBytesLE mem0.input.data 0 .b8 40 } }, ?_, ?_⟩
    · have hoff : mem0.input.offsetOf 0x400000000 8 = some 0 := by decide
      have hst : mem0.stack.offsetOf 0x400000000 8 = none := by decide
      dsimp only [GuestMem.store]
      simp [MemWidth.bytes, hst, hoff, mem0, inReg]
    · decide
  rcases hst1 with ⟨m1, hm1s, hm1l⟩
  rcases hst2 with ⟨m2, hm2s, hm2l⟩
  have hmem1 : vaultMemDeposit 0x400000000 25 hPos mem0 = some (25, m1) := by
    simp [vaultMemDeposit, hld0, hm1s]
  have hmem2 : checkedVaultMemDeposit 0x400000000 40 100 hCap mem0 = .ok 40 m2 := by
    have hadd : (0 : UInt64) + 40 = 40 := by decide
    simp [checkedVaultMemDeposit, hld0, hadd, hm2s]
  refine ⟨?_, ?_, ?_, ?_, h4, ⟨m1, ?_, hm1l⟩, ⟨m2, ?_, hm2l⟩, hdep1, by simp [hmem1]⟩
  · simpa [hdep1, optionU64ToLcnfOutcome] using h1
  · simpa [hdep2, optionU64ToLcnfOutcome] using h2
  · simpa [hdep1, optionU64ToLcnfOutcome] using h3.1
  · simpa [hdep1, optionU64ToLcnfOutcome] using h3.2
  · simpa [hmem1, memOptionToLcnfOutcome] using h5
  · simpa [hmem2] using h6

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.reflectDef_nonVacuous_witness

end Trjitt.Lcnf.ReflectDef
