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

/-- Project an `LcnfOutcome` back to `Option (UInt64 × GuestMem)` (used when a stateful
    `Option (UInt64 × GuestMem)` function mixes memory traps and explicit `none` aborts). -/
def lcnfOutcomeToOptionState : LcnfOutcome → Option (UInt64 × GuestMem)
  | .ok v m => some (v, m)
  | _       => none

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

theorem uint64_shl_mask63 (a b : UInt64) : a <<< (b &&& 63) = a <<< b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h63 : (63 : UInt64).toBitVec.toNat = 63 := by decide
  have h64 : (64 : UInt64).toBitVec.toNat = 64 := by decide
  have hmod : (b.toNat &&& 63) % 64 = b.toNat % 64 := by
    have hpow : (63 : Nat) = 2 ^ 6 - 1 := by decide
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
    simp
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and, BitVec.toNat_umod,
    BitVec.toNat_shiftLeft, BitVec.toNat_and, h63, h64, hmod]

theorem uint64_shr_mask63 (a b : UInt64) : a >>> (b &&& 63) = a >>> b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h63 : (63 : UInt64).toBitVec.toNat = 63 := by decide
  have h64 : (64 : UInt64).toBitVec.toNat = 64 := by decide
  have hmod : (b.toNat &&& 63) % 64 = b.toNat % 64 := by
    have hpow : (63 : Nat) = 2 ^ 6 - 1 := by decide
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
    simp
  simp [UInt64.toBitVec_shiftRight, UInt64.toBitVec_and, BitVec.toNat_umod,
    BitVec.toNat_ushiftRight, BitVec.toNat_and, h63, h64, hmod]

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

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.uint64_shl_mask63
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.uint64_shr_mask63
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono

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
  | memTok     (tokId : Nat)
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
  match name with
  | ``Eq =>
    if args.size == 3 then checkU64 .eq args[1]! args[2]! else return none
  | ``Ne =>
    if args.size == 3 then checkU64 .ne args[1]! args[2]! else return none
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
    if args.size == 4 then checkU64 .ne args[2]! args[3]! else return none
  | ``UInt64.decLt =>
    if args.size == 2 then checkU64 .lt args[0]! args[1]! else return none
  | ``UInt64.decLe =>
    if args.size == 2 then checkU64 .le args[0]! args[1]! else return none
  | _ => return none

private def jmpCondToPrimOp : JmpCond → LcnfPrimOp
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
  | .set => .and64

/-- Unfold generated `match_N` matcher applications into their underlying `Option.casesOn`
    / `Bool.casesOn` without unfolding arithmetic or `GuestMem` operations. -/
private def unfoldMatcherIfNeeded (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let some name := e.getAppFn.constName? | return e
  if ← Meta.isMatcher name then
    let e' ← Meta.deltaExpand e (fun n => n == name)
    return e'.headBeta.consumeMData
  return e

/-- Verify that `memExpr` refers to the currently active linear `GuestMem` token `curTok`. -/
private def expectLiveMemTok (env : FVarMap) (curTok : Nat) (memExpr : Expr) : ReflectM Unit := do
  let memExpr := memExpr.consumeMData
  match memExpr with
  | .fvar fid =>
    match env.get? fid with
    | some (.memTok tid) =>
      if tid == curTok then return ()
      else throwError m!"#trjitt_reflect_def: stale linear `GuestMem` variable `{memExpr}` (expected live token #{curTok}, got #{tid})"
    | _ => throwError m!"#trjitt_reflect_def: `{memExpr}` is not a bound linear `GuestMem` token"
  | _ => throwError m!"#trjitt_reflect_def: expected linear `GuestMem` variable, got `{memExpr}`"

mutual
/-- Reflect a pure `UInt64` value expression in CPS/ANF style, threading `curTok`. -/
private partial def reflectU64 (e : Expr) (env : FVarMap) (curTok : Nat)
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
    reflectLet name ty val body env curTok (fun env' tok' body' =>
      reflectU64 body' env' tok' cont)
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env curTok (fun env' tok' body' =>
      reflectU64 body' env' tok' cont)
  | _ =>
    if let some (op, lhs, rhs) ← matchU64BinOp? e then
      reflectU64 lhs env curTok fun aL tok1 =>
        reflectU64 rhs env tok1 fun aR tok2 => do
          let resId ← freshVar
          let rest ← cont (.var resId) tok2
          return .letVal ⟨resId, .many⟩ (.primOp op aL aR) rest
    else
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn.constName? with
      | some ``ite =>
        if args.size == 5 then
          reflectU64Branch args[1]! args[3]! args[4]! env curTok cont
        else throwError m!"#trjitt_reflect_def: unexpected `ite` arity in `{e}`"
      | some ``dite =>
        if args.size == 5 then
          reflectU64DiteBranch args[1]! args[3]! args[4]! env curTok cont
        else throwError m!"#trjitt_reflect_def: unexpected `dite` arity in `{e}`"
      | some ``cond =>
        if args.size == 4 then
          reflectU64BoolBranch args[1]! args[2]! args[3]! env curTok cont
        else throwError m!"#trjitt_reflect_def: unexpected `cond` arity in `{e}`"
      | some ``Bool.casesOn =>
        if args.size == 4 then
          -- `Bool.casesOn motive scrut falseCase trueCase`
          reflectU64BoolBranch args[1]! args[3]! args[2]! env curTok cont
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.casesOn` arity in `{e}`"
      | _ =>
        throwError m!"#trjitt_reflect_def: unsupported `UInt64` expression `{e}`"

/-- Non-tail `ite` producing a `UInt64` via a fresh lexical `jpDecl` join point
    (avoiding exponential continuation duplication and preserving QTT linearity). -/
private partial def reflectU64Branch (propCond thenE elseE : Expr) (env : FVarMap) (curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let jpId ← freshJp
  let resId ← freshVar
  let tokJp ← freshVar
  let jpBody ← cont (.var resId) tokJp
  let jmpCont : LcnfArg → Nat → ReflectM LcnfCode := fun v t =>
    return .jmp jpId [v, .var t]
  let body ← reflectPropBranch propCond env curTok
    (fun tokT => reflectU64 thenE env tokT jmpCont)
    (fun tokF => reflectU64 elseE env tokF jmpCont)
  return .jpDecl jpId [⟨resId, .many⟩, ⟨tokJp, .one⟩] jpBody body

private partial def reflectU64DiteBranch (propCond thenLam elseLam : Expr) (env : FVarMap) (curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let jpId ← freshJp
  let resId ← freshVar
  let tokJp ← freshVar
  let jpBody ← cont (.var resId) tokJp
  let jmpCont : LcnfArg → Nat → ReflectM LcnfCode := fun v t =>
    return .jmp jpId [v, .var t]
  let body ← reflectPropBranch propCond env curTok
    (fun tokT => reflectErasedProofLam thenLam env tokT fun envT tokT' eT =>
      reflectU64 eT envT tokT' jmpCont)
    (fun tokF => reflectErasedProofLam elseLam env tokF fun envF tokF' eF =>
      reflectU64 eF envF tokF' jmpCont)
  return .jpDecl jpId [⟨resId, .many⟩, ⟨tokJp, .one⟩] jpBody body

private partial def reflectU64BoolBranch (boolCond thenE elseE : Expr) (env : FVarMap) (curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let jpId ← freshJp
  let resId ← freshVar
  let tokJp ← freshVar
  let jpBody ← cont (.var resId) tokJp
  let jmpCont : LcnfArg → Nat → ReflectM LcnfCode := fun v t =>
    return .jmp jpId [v, .var t]
  let body ← reflectBoolBranch boolCond env curTok
    (fun tokT => reflectU64 thenE env tokT jmpCont)
    (fun tokF => reflectU64 elseE env tokF jmpCont)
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
private partial def reflectBoolAsScalar (e : Expr) (env : FVarMap) (curTok : Nat)
    (cont : LcnfArg → Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let e ← unfoldMatcherIfNeeded e
  match e with
  | .fvar fid =>
    match env.get? fid with
    | some (.boolScalar arg) => cont arg curTok
    | _ => throwError m!"#trjitt_reflect_def: unsupported `Bool` variable `{e}`"
  | .letE name ty val body _ =>
    reflectLet name ty val body env curTok (fun env' tok' body' =>
      reflectBoolAsScalar body' env' tok' cont)
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env curTok (fun env' tok' body' =>
      reflectBoolAsScalar body' env' tok' cont)
  | _ =>
    if e.isConstOf ``Bool.true then
      return ← cont (.litU64 1) curTok
    if e.isConstOf ``Bool.false then
      return ← cont (.litU64 0) curTok
    if let some (jcc, lhs, rhs) ← matchU64Cmp? e then
      reflectU64 lhs env curTok fun aL tok1 =>
        reflectU64 rhs env tok1 fun aR tok2 => do
          let resId ← freshVar
          let rest ← cont (.var resId) tok2
          return .letVal ⟨resId, .many⟩ (.primOp (jmpCondToPrimOp jcc) aL aR) rest
    else
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn.constName? with
      | some ``decide =>
        if args.size == 2 then
          if let some (jcc, lhs, rhs) ← matchU64Cmp? args[0]! then
            reflectU64 lhs env curTok fun aL tok1 =>
              reflectU64 rhs env tok1 fun aR tok2 => do
                let resId ← freshVar
                let rest ← cont (.var resId) tok2
                return .letVal ⟨resId, .many⟩ (.primOp (jmpCondToPrimOp jcc) aL aR) rest
          else
            throwError m!"#trjitt_reflect_def: unsupported `decide` predicate `{args[0]!}`"
        else throwError m!"#trjitt_reflect_def: unexpected `decide` arity in `{e}`"
      | some ``Bool.not =>
        if args.size == 1 then
          reflectBoolAsScalar args[0]! env curTok fun aB tok1 => do
            let resId ← freshVar
            let rest ← cont (.var resId) tok1
            return .letVal ⟨resId, .many⟩ (.primOp .xor64 aB (.litU64 1)) rest
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.not` arity in `{e}`"
      | some ``Bool.and =>
        if args.size == 2 then
          reflectBoolAsScalar args[0]! env curTok fun aL tok1 =>
            reflectBoolAsScalar args[1]! env tok1 fun aR tok2 => do
              let resId ← freshVar
              let rest ← cont (.var resId) tok2
              return .letVal ⟨resId, .many⟩ (.primOp .and64 aL aR) rest
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.and` arity in `{e}`"
      | some ``Bool.or =>
        if args.size == 2 then
          reflectBoolAsScalar args[0]! env curTok fun aL tok1 =>
            reflectBoolAsScalar args[1]! env tok1 fun aR tok2 => do
              let resId ← freshVar
              let rest ← cont (.var resId) tok2
              return .letVal ⟨resId, .many⟩ (.primOp .or64 aL aR) rest
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.or` arity in `{e}`"
      | _ =>
        throwError m!"#trjitt_reflect_def: unsupported `Bool` expression `{e}`"

/-- Branch directly on a `Bool`-valued condition into `thenK` / `elseK`. -/
private partial def reflectBoolBranch (bExpr : Expr) (env : FVarMap) (curTok : Nat)
    (thenK elseK : Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let bExpr ← unfoldMatcherIfNeeded bExpr
  if bExpr.isConstOf ``Bool.true then
    return ← thenK curTok
  if bExpr.isConstOf ``Bool.false then
    return ← elseK curTok
  if let some (jcc, lhs, rhs) ← matchU64Cmp? bExpr then
    reflectU64 lhs env curTok fun aL tok1 =>
      reflectU64 rhs env tok1 fun aR tok2 => do
        let tCode ← thenK tok2
        let fCode ← elseK tok2
        return .ifCond jcc aL aR tCode fCode
  else
    let fn := bExpr.getAppFn
    let args := bExpr.getAppArgs
    match fn.constName? with
    | some ``decide =>
      if args.size == 2 then
        reflectPropBranch args[0]! env curTok thenK elseK
      else throwError m!"#trjitt_reflect_def: unexpected `decide` arity in `{bExpr}`"
    | some ``Bool.not =>
      if args.size == 1 then
        reflectBoolBranch args[0]! env curTok elseK thenK
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.not` arity in `{bExpr}`"
    | some ``Bool.and =>
      if args.size == 2 then
        reflectBoolBranch args[0]! env curTok
          (fun tok1 => reflectBoolBranch args[1]! env tok1 thenK elseK)
          elseK
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.and` arity in `{bExpr}`"
    | some ``Bool.or =>
      if args.size == 2 then
        reflectBoolBranch args[0]! env curTok
          thenK
          (fun tok1 => reflectBoolBranch args[1]! env tok1 thenK elseK)
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.or` arity in `{bExpr}`"
    | _ =>
      reflectBoolAsScalar bExpr env curTok fun aB tok1 => do
        let tCode ← thenK tok1
        let fCode ← elseK tok1
        return .ifCond .ne aB (.litU64 0) tCode fCode

/-- Branch directly on a `Prop`-valued condition (`=`, `≠`, `<`, `≤`, `>`, `≥`, `¬`, `∧`, `∨`,
    or `b = true` for `b : Bool`) into `thenK` / `elseK`. -/
private partial def reflectPropBranch (pExpr : Expr) (env : FVarMap) (curTok : Nat)
    (thenK elseK : Nat → ReflectM LcnfCode) : ReflectM LcnfCode := do
  let pExpr := pExpr.consumeMData
  if let some (jcc, lhs, rhs) ← matchU64Cmp? pExpr then
    reflectU64 lhs env curTok fun aL tok1 =>
      reflectU64 rhs env tok1 fun aR tok2 => do
        let tCode ← thenK tok2
        let fCode ← elseK tok2
        return .ifCond jcc aL aR tCode fCode
  else
    let fn := pExpr.getAppFn
    let args := pExpr.getAppArgs
    match fn.constName? with
    | some ``Not =>
      if args.size == 1 then
        reflectPropBranch args[0]! env curTok elseK thenK
      else throwError m!"#trjitt_reflect_def: unexpected `Not` arity in `{pExpr}`"
    | some ``And =>
      if args.size == 2 then
        reflectPropBranch args[0]! env curTok
          (fun tok1 => reflectPropBranch args[1]! env tok1 thenK elseK)
          elseK
      else throwError m!"#trjitt_reflect_def: unexpected `And` arity in `{pExpr}`"
    | some ``Or =>
      if args.size == 2 then
        reflectPropBranch args[0]! env curTok
          thenK
          (fun tok1 => reflectPropBranch args[1]! env tok1 thenK elseK)
      else throwError m!"#trjitt_reflect_def: unexpected `Or` arity in `{pExpr}`"
    | some ``Eq =>
      if args.size == 3 && (← isBoolType args[0]!) then
        if args[2]!.consumeMData.isConstOf ``Bool.true then
          reflectBoolBranch args[1]! env curTok thenK elseK
        else if args[2]!.consumeMData.isConstOf ``Bool.false then
          reflectBoolBranch args[1]! env curTok elseK thenK
        else if args[1]!.consumeMData.isConstOf ``Bool.true then
          reflectBoolBranch args[2]! env curTok thenK elseK
        else if args[1]!.consumeMData.isConstOf ``Bool.false then
          reflectBoolBranch args[2]! env curTok elseK thenK
        else
          throwError m!"#trjitt_reflect_def: unsupported `Bool` equality condition `{pExpr}`"
      else
        throwError m!"#trjitt_reflect_def: unsupported equality condition `{pExpr}`"
    | _ =>
      throwError m!"#trjitt_reflect_def: unsupported `Prop` condition `{pExpr}`"

/-- Reflect a `let name : ty := val; body` binding (handling `Prop` erasure, `UInt64`,
    and `Bool` bindings). -/
private partial def reflectLet (name : Name) (ty val body : Expr) (env : FVarMap) (curTok : Nat)
    (k : FVarMap → Nat → Expr → ReflectM LcnfCode) : ReflectM LcnfCode := do
  if ← Meta.isProp ty then
    withLocalDeclD name ty fun fvar => do
      let pid ← freshVar
      let env' := env.insert fvar.fvarId! .erased
      let rest ← k env' curTok (body.instantiate1 fvar)
      return .letVal ⟨pid, .zero⟩ .erasedProof rest
  else if ← isUInt64Type ty then
    reflectU64 val env curTok fun aVal tok1 =>
      withLocalDeclD name ty fun fvar => do
        let pid ← freshVar
        let env' := env.insert fvar.fvarId! (.scalar (.var pid))
        let rest ← k env' tok1 (body.instantiate1 fvar)
        return .letVal ⟨pid, .many⟩ (.arg aVal) rest
  else if ← isBoolType ty then
    reflectBoolAsScalar val env curTok fun aVal tok1 =>
      withLocalDeclD name ty fun fvar => do
        let pid ← freshVar
        let env' := env.insert fvar.fvarId! (.boolScalar (.var pid))
        let rest ← k env' tok1 (body.instantiate1 fvar)
        return .letVal ⟨pid, .many⟩ (.arg aVal) rest
  else if ← isGuestMemType ty then
    expectLiveMemTok env curTok val
    withLocalDeclD name ty fun fvar => do
      let env' := env.insert fvar.fvarId! (.memTok curTok)
      k env' curTok (body.instantiate1 fvar)
  else
    throwError m!"#trjitt_reflect_def: unsupported `let` binding `{name} : {ty}`"

/-- Reflect a `GuestMem.load` or `GuestMem.store` continuation (shared by `Option.casesOn`
    and `Option.bind` / `Bind.bind`). -/
private partial def reflectMemOpBind (retKind : RetKind) (scrut : Expr) (noneArm? : Option Expr)
    (someLam : Expr) (env : FVarMap) (curTok : Nat) : ReflectM LcnfCode := do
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
    expectLiveMemTok env curTok memExpr
    reflectU64 addrExpr env curTok fun addrArg tok1 => do
      let valId ← freshVar
      let tokOut ← freshVar
      -- Update the memory variable mapping to the fresh linear token `tokOut`
      let envWithTok :=
        match memExpr.consumeMData with
        | .fvar mf => env.insert mf (.memTok tokOut)
        | _        => env
      let someLam := someLam.consumeMData
      match someLam with
      | .lam vName vDom vBody vBi =>
        withLocalDecl vName vBi vDom fun vfvar => do
          let env' := envWithTok.insert vfvar.fvarId! (.scalar (.var valId))
          let bodyCode ← reflectTail retKind (vBody.instantiate1 vfvar) env' tokOut
          return .letMemLoad ⟨valId, .many⟩ ⟨tokOut, .one⟩ w addrArg 0 (.var tok1) bodyCode
      | _ =>
        throwError m!"#trjitt_reflect_def: expected lambda after `GuestMem.load`, got `{someLam}`"
  else if sfn.isConstOf ``Trjitt.Sbpf.GuestMem.store && sargs.size == 4 then
    let memExpr := sargs[0]!
    let w ← extractMemWidth sargs[1]!
    let addrExpr := sargs[2]!
    let valExpr := sargs[3]!
    expectLiveMemTok env curTok memExpr
    reflectU64 addrExpr env curTok fun addrArg tok1 =>
      reflectU64 valExpr env tok1 fun valArg tok2 => do
        let tokOut ← freshVar
        let someLam := someLam.consumeMData
        match someLam with
        | .lam mName mDom mBody mBi =>
          withLocalDecl mName mBi mDom fun mfvar => do
            -- Old memory fvar keeps stale `tok2` (cannot be reused!); new fvar owns `tokOut`.
            let env' := env.insert mfvar.fvarId! (.memTok tokOut)
            let bodyCode ← reflectTail retKind (mBody.instantiate1 mfvar) env' tokOut
            return .letMemStore ⟨tokOut, .one⟩ w addrArg 0 valArg (.var tok2) bodyCode
        | _ =>
          throwError m!"#trjitt_reflect_def: expected lambda after `GuestMem.store`, got `{someLam}`"
  else
    throwError m!"#trjitt_reflect_def: unsupported `Option` scrutinee `{scrut}` (expected `GuestMem.load` or `GuestMem.store`)"

/-- Reflect a tail-position function body producing `retKind`. -/
private partial def reflectTail (retKind : RetKind) (e : Expr) (env : FVarMap)
    (curTok : Nat) : ReflectM LcnfCode := do
  let e ← unfoldMatcherIfNeeded e
  match e with
  | .letE name ty val body _ =>
    reflectLet name ty val body env curTok (fun env' tok' body' =>
      reflectTail retKind body' env' tok')
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env curTok (fun env' tok' body' =>
      reflectTail retKind body' env' tok')
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn.constName? with
    | some ``ite =>
      if args.size == 5 then
        reflectPropBranch args[1]! env curTok
          (fun tokT => reflectTail retKind args[3]! env tokT)
          (fun tokF => reflectTail retKind args[4]! env tokF)
      else throwError m!"#trjitt_reflect_def: unexpected `ite` arity in `{e}`"
    | some ``dite =>
      if args.size == 5 then
        reflectPropBranch args[1]! env curTok
          (fun tokT => reflectErasedProofLam args[3]! env tokT fun envT tokT' eT =>
            reflectTail retKind eT envT tokT')
          (fun tokF => reflectErasedProofLam args[4]! env tokF fun envF tokF' eF =>
            reflectTail retKind eF envF tokF')
      else throwError m!"#trjitt_reflect_def: unexpected `dite` arity in `{e}`"
    | some ``cond =>
      if args.size == 4 then
        reflectBoolBranch args[1]! env curTok
          (fun tokT => reflectTail retKind args[2]! env tokT)
          (fun tokF => reflectTail retKind args[3]! env tokF)
      else throwError m!"#trjitt_reflect_def: unexpected `cond` arity in `{e}`"
    | some ``Bool.casesOn =>
      if args.size == 4 then
        reflectBoolBranch args[1]! env curTok
          (fun tokT => reflectTail retKind args[3]! env tokT)
          (fun tokF => reflectTail retKind args[2]! env tokF)
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.casesOn` arity in `{e}`"
    | some ``Option.casesOn =>
      -- `Option.casesOn α motive scrut noneArm someLam`
      if args.size == 5 then
        reflectMemOpBind retKind args[2]! (some args[3]!) args[4]! env curTok
      else throwError m!"#trjitt_reflect_def: unexpected `Option.casesOn` arity in `{e}`"
    | some ``Bind.bind =>
      -- `Bind.bind m inst α β scrut someLam`
      if args.size == 6 then
        reflectMemOpBind retKind args[4]! none args[5]! env curTok
      else throwError m!"#trjitt_reflect_def: unexpected `Bind.bind` arity in `{e}`"
    | some ``Option.bind =>
      -- `Option.bind α β scrut someLam`
      if args.size == 4 then
        reflectMemOpBind retKind args[2]! none args[3]! env curTok
      else throwError m!"#trjitt_reflect_def: unexpected `Option.bind` arity in `{e}`"
    | _ =>
      match retKind with
      | .u64 =>
        reflectU64 e env curTok fun rv tok => return .ret rv (.var tok)
      | .optionU64 =>
        match fn.constName? with
        | some ``Option.some =>
          if args.size == 2 then
            reflectU64 args[1]! env curTok fun rv tok => return .ret rv (.var tok)
          else throwError m!"#trjitt_reflect_def: unexpected `Option.some` arity in `{e}`"
        | some ``Pure.pure =>
          if args.size == 4 then
            reflectU64 args[3]! env curTok fun rv tok => return .ret rv (.var tok)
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
              expectLiveMemTok env curTok memE
              reflectU64 valE env curTok fun rv tok => return .ret rv (.var tok)
            else throwError m!"#trjitt_reflect_def: expected `some (val, mem)`, got `{e}`"
          else throwError m!"#trjitt_reflect_def: unexpected `Option.some` arity in `{e}`"
        | some ``Pure.pure =>
          if args.size == 4 then
            let pairE := args[3]!.consumeMData
            if pairE.getAppFn.isConstOf ``Prod.mk && pairE.getAppArgs.size == 4 then
              let valE := pairE.getAppArgs[2]!
              let memE := pairE.getAppArgs[3]!
              expectLiveMemTok env curTok memE
              reflectU64 valE env curTok fun rv tok => return .ret rv (.var tok)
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
            expectLiveMemTok env curTok args[1]!
            reflectU64 args[0]! env curTok fun rv tok => return .ret rv (.var tok)
          else throwError m!"#trjitt_reflect_def: unexpected `LcnfOutcome.ok` arity in `{e}`"
        | some ``Trjitt.Lcnf.LcnfOutcome.abort =>
          if args.size == 2 then
            let some errCode := extractU64Lit? args[0]!
              | throwError m!"#trjitt_reflect_def: `LcnfOutcome.abort` error code must be a `UInt64` literal, got `{args[0]!}`"
            expectLiveMemTok env curTok args[1]!
            return .abortWith errCode (.var curTok)
          else throwError m!"#trjitt_reflect_def: unexpected `LcnfOutcome.abort` arity in `{e}`"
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
    ReflectM (List LcnfParam × List ReflectedParamInfo × FVarMap × Option Nat) := do
  let mut lcnfParams : List LcnfParam := []
  let mut origParams : List ReflectedParamInfo := []
  let mut fvarMap : FVarMap := {}
  let mut memTokOpt : Option Nat := none
  for x in xs do
    let decl ← x.fvarId!.getDecl
    let pid ← freshVar
    if ← Meta.isProp decl.type then
      lcnfParams := lcnfParams ++ [LcnfParam.mk pid .zero]
      origParams := origParams ++ [ReflectedParamInfo.mk decl.userName .zero pid decl.type]
      fvarMap := fvarMap.insert x.fvarId! .erased
    else if ← isUInt64Type decl.type then
      lcnfParams := lcnfParams ++ [LcnfParam.mk pid .many]
      origParams := origParams ++ [ReflectedParamInfo.mk decl.userName .many pid decl.type]
      fvarMap := fvarMap.insert x.fvarId! (.scalar (.var pid))
    else if ← isGuestMemType decl.type then
      if memTokOpt.isSome then
        throwError m!"#trjitt_reflect_def: `{fnName}` has multiple `GuestMem` parameters; expected at most one linear token"
      lcnfParams := lcnfParams ++ [LcnfParam.mk pid .one]
      origParams := origParams ++ [ReflectedParamInfo.mk decl.userName .one pid decl.type]
      fvarMap := fvarMap.insert x.fvarId! (.memTok pid)
      memTokOpt := some pid
    else
      throwError m!"#trjitt_reflect_def: unsupported parameter `{decl.userName} : {decl.type}` in `{fnName}` (expected `UInt64`, `GuestMem`, or `Prop`)"
  return (lcnfParams, origParams, fvarMap, memTokOpt)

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
        | some tid => return (lcnfParams, tid, true)
        | none =>
          let tid ← freshVar
          return (lcnfParams ++ [LcnfParam.mk tid .one], tid, false) : ReflectM (List LcnfParam × Nat × Bool)
      ).run st1
    let (bodyCode, st3) ← (reflectTail retKind body fvarMap curTok).run st2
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
      | rfl
      | (split <;> (try simp only [*,
          Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
          Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set,
          Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
          Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome,
          Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome,
          Trjitt.Lcnf.ReflectDef.lcnfOutcomeToOptionState,
          Trjitt.Lcnf.ReflectDef.effMemAddr_zero,
          Trjitt.Lcnf.ReflectDef.uint64_shl_mask63,
          Trjitt.Lcnf.ReflectDef.uint64_shr_mask63,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_eq,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_ne,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_lt,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_le,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_gt,
          Trjitt.Lcnf.ReflectDef.if_evalJcc64_ge,
          Trjitt.Lcnf.ReflectDef.evalJcc64_ne_bool01,
          Trjitt.Lcnf.ReflectDef.evalJcc64_eq_bool01,
          Trjitt.Lcnf.ReflectDef.if_bool_not,
          Trjitt.Lcnf.ReflectDef.if_beq_u64_true,
          Trjitt.Lcnf.ReflectDef.if_bne_u64_true,
          Trjitt.Lcnf.ReflectDef.cond_eq_ite_bool,
          Trjitt.Lcnf.ReflectDef.if_not_prop_eq,
          Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
          Option.bind_eq_bind, Option.bind, Pure.pure, Bind.bind,
          Bool.or_false, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]) <;>
          trjitt_reflect_split_close)
    ))

syntax "trjitt_reflect_ne_oof_close" : tactic
macro_rules
  | `(tactic| trjitt_reflect_ne_oof_close) =>
    `(tactic| (
      first
      | (intro h; cases h)
      | (split <;> (try simp only [*,
          Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
          Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set,
          Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
          Trjitt.Lcnf.ReflectDef.effMemAddr_zero, Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
          Bool.or_false, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]) <;>
          trjitt_reflect_ne_oof_close)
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
        Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set,
        Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
        Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome,
        Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome,
        Trjitt.Lcnf.ReflectDef.lcnfOutcomeToOptionState,
        Trjitt.Lcnf.ReflectDef.effMemAddr_zero,
        Trjitt.Lcnf.ReflectDef.uint64_shl_mask63,
        Trjitt.Lcnf.ReflectDef.uint64_shr_mask63,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_eq,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_ne,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_lt,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_le,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_gt,
        Trjitt.Lcnf.ReflectDef.if_evalJcc64_ge,
        Trjitt.Lcnf.ReflectDef.evalJcc64_ne_bool01,
        Trjitt.Lcnf.ReflectDef.evalJcc64_eq_bool01,
        Trjitt.Lcnf.ReflectDef.if_bool_not,
        Trjitt.Lcnf.ReflectDef.if_beq_u64_true,
        Trjitt.Lcnf.ReflectDef.if_bne_u64_true,
        Trjitt.Lcnf.ReflectDef.cond_eq_ite_bool,
        Trjitt.Lcnf.ReflectDef.if_not_prop_eq,
        Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
        Option.bind_eq_bind, Option.bind, Pure.pure, Bind.bind,
        Bool.or_false, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
      trjitt_reflect_split_close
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
  let mut piParams : List (Ident × Term) := []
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
    piParams := piParams ++ [(pid, tyTerm)]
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
      piParams := piParams ++ [(mid, memTy)]
      allIntroIds := allIntroIds.push mid
      pure mid
  let fuelId := mkIdent `fuel
  let hFuelId := mkIdent `hFuel
  let minFuelTerm := natToTerm res.minFuel
  let natTy ← `(Nat)
  let hFuelTy ← `($minFuelTerm ≤ $fuelId)
  piParams := piParams ++ [(fuelId, natTy), (hFuelId, hFuelTy)]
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
    let eqType ← buildPiType piParams eqBody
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
    let impType ← buildPiType piParams impBody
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
    let eqType ← buildPiType piParams eqBody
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
    let impType ← buildPiType piParams impBody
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
      let eqType ← buildPiType piParams eqBody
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
      let impType ← buildPiType piParams impBody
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
      let eqBody ← `(Trjitt.Lcnf.ReflectDef.lcnfOutcomeToOptionState
        (Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId) = $fnCallTerm)
      let eqType ← buildPiType piParams eqBody
      let eqCmd ← `(command|
        theorem $eqId : $eqType := by
          intro $allIntroIds*
          have hne : Trjitt.Lcnf.evalLcnfFun $minFuelTerm $targetIdent $manyListTerm $memId ≠ .outOfFuel := by
            unfold $targetIdent
            simp only [
              Trjitt.Lcnf.evalLcnfFun, Trjitt.Lcnf.evalLcnfFunWithGhost,
              Trjitt.Lcnf.initFunEnv, Trjitt.Lcnf.initFunEnvWithGhost, Trjitt.Lcnf.initFunEnvAux,
              Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
              Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set,
              Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
              Trjitt.Lcnf.ReflectDef.effMemAddr_zero, Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
              Bool.or_false, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
            repeat (first | (intro h; cases h) | (split <;> simp only [*,
              Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
              Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set,
              Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
              Trjitt.Lcnf.ReflectDef.effMemAddr_zero, Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
              Bool.or_false, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]))
          rw [Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono rfl hne $hFuelId]
          trjitt_reflect_close_bridge $targetIdent $fnGlobalId)
      elabCommand eqCmd
      let impBody ← `(
        Trjitt.Lcnf.ReflectDef.lcnfOutcomeToOptionState
          (Trjitt.Lcnf.evalLcnfFun $fuelId (Trjitt.Lcnf.eraseZeroQtyFun $targetIdent) $manyListTerm $memId) =
          $fnCallTerm ∧
        Trjitt.Lcnf.ReflectDef.lcnfOutcomeToOptionState
          (Trjitt.Lcnf.evalLcnfImpFun $fuelId $targetIdent $manyListTerm $memId) =
          $fnCallTerm)
      let impType ← buildPiType piParams impBody
      let impCmd ← `(command|
        theorem $impId : $impType := by
          intro $allIntroIds*
          have hbase := $eqCallTerm
          have hne : Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId ≠ .outOfFuel := by
            have hne0 : Trjitt.Lcnf.evalLcnfFun $minFuelTerm $targetIdent $manyListTerm $memId ≠ .outOfFuel := by
              unfold $targetIdent
              simp only [
                Trjitt.Lcnf.evalLcnfFun, Trjitt.Lcnf.evalLcnfFunWithGhost,
                Trjitt.Lcnf.initFunEnv, Trjitt.Lcnf.initFunEnvWithGhost, Trjitt.Lcnf.initFunEnvAux,
                Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
                Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set,
                Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
                Trjitt.Lcnf.ReflectDef.effMemAddr_zero, Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
                Bool.or_false, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
              repeat (first | (intro h; cases h) | (split <;> simp only [*,
                Trjitt.Lcnf.evalLcnf, Trjitt.Lcnf.evalArgU64, Trjitt.Lcnf.evalArgMem,
                Trjitt.Lcnf.evalArg, Trjitt.Lcnf.evalPrimOp, Trjitt.Lcnf.LcnfEnv.set,
                Trjitt.Lcnf.findJpWithTail, Trjitt.Lcnf.bindJpParams,
                Trjitt.Lcnf.ReflectDef.effMemAddr_zero, Trjitt.Lcnf.ReflectDef.lcnfQty_bne_self,
                Bool.or_false, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]))
            rw [Trjitt.Lcnf.ReflectDef.evalLcnfFun_fuel_mono rfl hne0 $hFuelId]
            exact hne0
          constructor
          · rw [Trjitt.Lcnf.lcnf_zero_erasure_fun_sound $targetIdent $qttId $fuelId $manyListTerm $memId
              (fun _ => some .erased) _ rfl hne]
            exact hbase
          · rw [← Trjitt.Lcnf.checkLinearToken_fun_sound_default $targetIdent $qttId $fuelId $manyListTerm $memId]
            exact hbase)
      elabCommand impCmd
  | .lcnfOutcome =>
    let eqBody ← `(Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId = $fnCallTerm)
    let eqType ← buildPiType piParams eqBody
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
    let impType ← buildPiType piParams impBody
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

/-! ### 6. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness confirming all 4 reflected contracts evaluate cleanly on concrete
    inputs, match their original Lean 4 definitions, and satisfy `checkQttLinearFun = true`. -/
theorem reflectDef_nonVacuous_witness :
    let emptyReg : MemRegion := { vaddr := 0, data := ByteArray.empty, writable := false }
    let inReg : MemRegion := { vaddr := 0x400000000, data := ByteArray.mk (Array.replicate 16 0), writable := true }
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
      simp [GuestMem.store, MemWidth.bytes, hst, hoff, mem0, inReg]
    · decide
  have hst2 : ∃ m2, mem0.store .b8 0x400000000 40 = some m2 ∧ m2.load .b8 0x400000000 = some 40 := by
    refine ⟨{ mem0 with input := { mem0.input with data := writeBytesLE mem0.input.data 0 .b8 40 } }, ?_, ?_⟩
    · have hoff : mem0.input.offsetOf 0x400000000 8 = some 0 := by decide
      have hst : mem0.stack.offsetOf 0x400000000 8 = none := by decide
      simp [GuestMem.store, MemWidth.bytes, hst, hoff, mem0, inReg]
    · decide
  rcases hst1 with ⟨m1, hm1s, hm1l⟩
  rcases hst2 with ⟨m2, hm2s, hm2l⟩
  have hmem1 : vaultMemDeposit 0x400000000 25 hPos mem0 = some (25, m1) := by
    simp [vaultMemDeposit, hld0, hm1s]
  have hmem2 : checkedVaultMemDeposit 0x400000000 40 100 hCap mem0 = .ok 40 m2 := by
    have hlt1 : ¬((0 : UInt64) + 40 < 0) := by decide
    have hlt2 : ¬((100 : UInt64) < (0 : UInt64) + 40) := by decide
    have hadd : (0 : UInt64) + 40 = 40 := by decide
    simp [checkedVaultMemDeposit, hld0, hlt1, hlt2, hadd, hm2s]
  refine ⟨?_, ?_, ?_, ?_, h4, ⟨m1, ?_, hm1l⟩, ⟨m2, ?_, hm2l⟩, hdep1, by simp [hmem1]⟩
  · simpa [hdep1, optionU64ToLcnfOutcome] using h1
  · simpa [hdep2, optionU64ToLcnfOutcome] using h2
  · simpa [hdep1, optionU64ToLcnfOutcome] using h3.1
  · simpa [hdep1, optionU64ToLcnfOutcome] using h3.2
  · simpa [hmem1, memOptionToLcnfOutcome] using h5
  · simpa [hmem2] using h6

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.reflectDef_nonVacuous_witness

end Trjitt.Lcnf.ReflectDef
