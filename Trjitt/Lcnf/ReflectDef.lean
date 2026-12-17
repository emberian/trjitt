/-
  Trjitt.Lcnf.ReflectDef
  `#trjitt_reflect_def f as fLcnf`: an ordinary Lean definition as an LCNF function, with a
  kernel-checked proof that the two agree.

  The command reads the definition `f` (`UInt64` arithmetic and comparisons, `let`, `if`,
  `if h :`, `cond`, `Bool` operators, `match mem.load ..` / `match mem.store ..` or their
  `Option` `do` form, `Prop` parameters) and emits `def fLcnf : LcnfFun`. While it reflects
  each subterm it also builds, from the rules in `Trjitt.Lcnf.Bridge`, a proof that the emitted
  code evaluates to that subterm: one rule application per emitted LCNF node, with every
  environment read closed by `Eq.refl`. The kernel checks the resulting proof, so the reflector
  itself is not trusted. The proof's size grows with the size of the program; a `let` bound to
  an `if` becomes a join point whose body is proved once for an arbitrary value.

  For every reflected definition the command adds
  - `fLcnf_qtt_linear : checkQttLinearFun fLcnf = true` (by `decide`),
  - `fLcnf_sem`: for all arguments, memories and `fuel ≥ minFuel`, `evalLcnfFun` does not run
    out of fuel and its outcome stands for `f args` (the conjunction of the next two),
  - `fLcnf_eq_lean_def`: `evalLcnfFun fuel fLcnf [args] mem` equals `f args` (through the
    adapter of the return type: `.ok (f ..) mem` for `UInt64`, `optionU64ToLcnfOutcome`,
    `memOptionToLcnfOutcome`, or the relation `LcnfMatchesOptionState` when an
    `Option (UInt64 × GuestMem)` definition returns `none` itself),
  - `fLcnf_ne_outOfFuel`: `evalLcnfFun fuel fLcnf [args] mem ≠ .outOfFuel`,
  - `fLcnf_erased_and_imp_eq_lean_def`: the same equation for the `.zero`-erased function and
    for the imperative semantics (`lcnf_zero_erasure_fun_sound`,
    `checkLinearToken_fun_sound_default`).
  Every 16 nested binders the proof is closed off as an auxiliary theorem `fLcnf.sem_aux_i`
  over the variables in scope (see `sealEvery`).

  Measured on `Trjitt.Compile.Weth.wethTransfer` (181 lines, 2026-12-17): the file checks in
  2.4 s and 1.2 GB; the same body repeated twice in 2.8 s and 1.4 GB, four times in 5.6 s and
  1.9 GB, eight times in 23 s and 3.7 GB. The growth past twice comes from the kernel comparing
  the reflected term with the definition under its nested binders.
-/

import Lean
import Trjitt.Lcnf.LinearCheck
import Trjitt.Lcnf.Bridge
import Trjitt.AxiomGate

namespace Trjitt.Lcnf.ReflectDef

open Lean Meta Elab Command
open Trjitt.Sbpf Trjitt.Lcnf

/-! ### 1. Return-type adapters -/

/-- An `Option UInt64` result as an outcome: `none` is `.abort errCode mem`. -/
def optionU64ToLcnfOutcome (errCode : UInt64) (mem : GuestMem) : Option UInt64 → LcnfOutcome
  | some v => .ok v mem
  | none   => .abort errCode mem

/-- An `Option (UInt64 × GuestMem)` result as an outcome: `none` (a failed load or store) is
    `.trap .accessViolation`. -/
def memOptionToLcnfOutcome : Option (UInt64 × GuestMem) → LcnfOutcome
  | some (v, m) => .ok v m
  | none        => .trap .accessViolation

/-- How an outcome stands for an `Option (UInt64 × GuestMem)` result that can be `none` both by
    a failed load or store and by an explicit `none`: `some (v, m)` is `.ok v m`, and `none` is
    `.abort errCode _` or `.trap .accessViolation`. No other outcome stands for anything. -/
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

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.lcnfMatchesOptionState_ne_outOfFuel

/-! ### 2. Fuel bound -/

mutual
/-- Upper bound on the `evalLcnf` steps along any path of loop-free code. -/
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

/-! ### 3. Terms for the emitted code -/

private def natE (n : Nat) : Expr := mkRawNatLit n

private def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

private def qtyE : LcnfQty → Expr
  | .zero => mkConst ``LcnfQty.zero
  | .one  => mkConst ``LcnfQty.one
  | .many => mkConst ``LcnfQty.many

private def paramE (id : Nat) (q : LcnfQty) : Expr :=
  mkApp2 (mkConst ``LcnfParam.mk) (natE id) (qtyE q)

private def paramsE (ps : List LcnfParam) : Expr :=
  listE (mkConst ``LcnfParam) (ps.map fun p => paramE p.id p.qty)

private def varE (id : Nat) : Expr := mkApp (mkConst ``LcnfArg.var) (natE id)

private def primOpE (op : LcnfPrimOp) : Expr :=
  mkConst <| match op with
  | .add64 => ``LcnfPrimOp.add64 | .sub64 => ``LcnfPrimOp.sub64 | .mul64 => ``LcnfPrimOp.mul64
  | .udiv64Checked => ``LcnfPrimOp.udiv64Checked | .umod64Checked => ``LcnfPrimOp.umod64Checked
  | .sdiv64Checked => ``LcnfPrimOp.sdiv64Checked | .smod64Checked => ``LcnfPrimOp.smod64Checked
  | .and64 => ``LcnfPrimOp.and64 | .or64 => ``LcnfPrimOp.or64 | .xor64 => ``LcnfPrimOp.xor64
  | .shl64 => ``LcnfPrimOp.shl64 | .shr64 => ``LcnfPrimOp.shr64 | .arsh64 => ``LcnfPrimOp.arsh64
  | .add32 => ``LcnfPrimOp.add32 | .sub32 => ``LcnfPrimOp.sub32 | .mul32 => ``LcnfPrimOp.mul32
  | .udiv32Checked => ``LcnfPrimOp.udiv32Checked | .umod32Checked => ``LcnfPrimOp.umod32Checked
  | .and32 => ``LcnfPrimOp.and32 | .or32 => ``LcnfPrimOp.or32 | .xor32 => ``LcnfPrimOp.xor32
  | .shl32 => ``LcnfPrimOp.shl32 | .shr32 => ``LcnfPrimOp.shr32 | .arsh32 => ``LcnfPrimOp.arsh32
  | .cmpEq => ``LcnfPrimOp.cmpEq | .cmpNe => ``LcnfPrimOp.cmpNe | .cmpLt => ``LcnfPrimOp.cmpLt
  | .cmpLe => ``LcnfPrimOp.cmpLe | .cmpGt => ``LcnfPrimOp.cmpGt | .cmpGe => ``LcnfPrimOp.cmpGe
  | .cmpUlt => ``LcnfPrimOp.cmpUlt | .cmpUle => ``LcnfPrimOp.cmpUle
  | .cmpUgt => ``LcnfPrimOp.cmpUgt | .cmpUge => ``LcnfPrimOp.cmpUge

private def memWidthE : MemWidth → Expr
  | .b1 => mkConst ``MemWidth.b1 | .b2 => mkConst ``MemWidth.b2
  | .b4 => mkConst ``MemWidth.b4 | .b8 => mkConst ``MemWidth.b8

private def jmpCondE : JmpCond → Expr
  | .eq => mkConst ``JmpCond.eq | .gt => mkConst ``JmpCond.gt | .ge => mkConst ``JmpCond.ge
  | .set => mkConst ``JmpCond.set | .ne => mkConst ``JmpCond.ne | .sgt => mkConst ``JmpCond.sgt
  | .sge => mkConst ``JmpCond.sge | .lt => mkConst ``JmpCond.lt | .le => mkConst ``JmpCond.le
  | .slt => mkConst ``JmpCond.slt | .sle => mkConst ``JmpCond.sle

private def u64T : Expr := mkConst ``UInt64
private def memT : Expr := mkConst ``GuestMem
private def boolT : Expr := mkConst ``Bool
private def outT : Expr := mkConst ``LcnfOutcome

private def setE (env : Expr) (id : Nat) (v : Expr) : Expr :=
  mkApp3 (mkConst ``LcnfEnv.set) env (natE id) v
private def u64V (v : Expr) : Expr := mkApp (mkConst ``LcnfVal.u64) v
private def memV (m : Expr) : Expr := mkApp (mkConst ``LcnfVal.memTok) m
private def erasedV : Expr := mkConst ``LcnfVal.erased

private def someE (ty v : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) ty v
private def noneE (ty : Expr) : Expr := mkApp (mkConst ``Option.none [0]) ty
/-- `Eq.refl` at a type in `Type`. -/
private def reflE (ty v : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty v
private def someReflE (ty v : Expr) : Expr := reflE (mkApp (mkConst ``Option [0]) ty) (someE ty v)
private def okE (v m : Expr) : Expr := mkApp2 (mkConst ``LcnfOutcome.ok) v m
private def abortE (c m : Expr) : Expr := mkApp2 (mkConst ``LcnfOutcome.abort) c m
private def trapAvE : Expr := mkApp (mkConst ``LcnfOutcome.trap) (mkConst ``ExitCode.accessViolation)
private def trapDivE : Expr :=
  mkApp (mkConst ``LcnfOutcome.trap) (mkConst ``ExitCode.divByZeroOrOverflow)
private def b2uE (b : Expr) : Expr := mkApp (mkConst ``Bridge.b2u) b
private def eqTrueE (b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) boolT b (mkConst ``Bool.true)
private def decEqTrueE (b : Expr) : Expr :=
  mkApp2 (mkConst ``instDecidableEqBool) b (mkConst ``Bool.true)
private def iteE (α P inst a b : Expr) : Expr := mkAppN (mkConst ``ite [1]) #[α, P, inst, a, b]

/-! ### 4. Reflector -/

private inductive RetKind where
  | u64
  | optionU64
  | optionState
  | lcnfOutcome
  deriving Repr, DecidableEq

/-- An LCNF argument together with its term and the Lean value it holds. For a `Bool` kept as
    `0`/`1`, `val` is `b2u b` and `bool` is `b`. -/
private structure Arg where
  arg  : LcnfArg
  e    : Expr
  val  : Expr
  bool : Expr := default

private def varArg (id : Nat) (val : Expr) : Arg := { arg := .var id, e := varE id, val }

private inductive ReflectedBinding where
  | scalar     (a : Arg)
  | boolScalar (a : Arg)
  | memVar     (gen : Nat)
  | erased

/-- The point where a fragment of code starts: its environment, its join points, and the
    memory each live token holds. -/
private structure Ctx where
  envE  : Expr
  jpsE  : Expr
  toks  : Std.HashMap Nat Expr
  /-- Binders entered since the start of the definition. -/
  depth : Nat := 0

private def Ctx.setU64 (c : Ctx) (id : Nat) (v : Expr) : Ctx := { c with envE := setE c.envE id (u64V v) }

/-- Emitted code with its term, the fuel it needs, the Lean term it stands for, and the proof
    `Sem rel n env jps codeE r` (`env`, `jps` from the `Ctx` it was emitted in). -/
private structure Out where
  code  : LcnfCode
  codeE : Expr
  n     : Nat
  r     : Expr
  pf    : Expr
  env   : Expr
  jps   : Expr

private structure ReflectState where
  nextVar         : Nat := 0
  nextJp          : Nat := 0
  hasExplicitNone : Bool := false
  abortErrCode    : UInt64 := 1
  retKind         : RetKind := .u64
  /-- Return type of the definition. -/
  alpha           : Expr := default
  /-- The relation between outcomes and values of `alpha`. -/
  rel             : Expr := default
  /-- The memory argument of the function. -/
  memE            : Expr := default
  /-- The abort code of `none`, as a term. -/
  errE            : Expr := default
  /-- For `Option (UInt64 × GuestMem)` results, `rel` is a local and these are its three leaf
      facts, instantiated once the reflector knows whether the definition returns `none`. -/
  hTrap           : Expr := default
  hRet            : Expr := default
  hNone           : Expr := default
  /-- Prefix of the auxiliary theorems the proof is cut into, and the next index. -/
  auxBase         : Name := .anonymous
  auxNext         : Nat := 0

private abbrev ReflectM := StateRefT ReflectState MetaM

private abbrev Cont := Arg → Nat → Ctx → ReflectM Out

private def freshVar : ReflectM Nat := do
  let st ← get
  set { st with nextVar := st.nextVar + 1 }
  return st.nextVar

private def freshJp : ReflectM Nat := do
  let st ← get
  set { st with nextJp := st.nextJp + 1 }
  return st.nextJp

/-- A rule of `Trjitt.Lcnf.Bridge` applied to the return type and relation, then `args`. -/
private def rule (n : Name) (args : Array Expr) : ReflectM Expr := do
  let st ← get
  return mkAppN (mkConst n) (#[st.alpha, st.rel] ++ args)

/-- Restate the related term of `o` by an equation `h : o.r = b`. -/
private def convert (o : Out) (h : Expr) : ReflectM Out := do
  let ty ← whnfR (← inferType h)
  let some (_, a, b) := ty.eq? | throwError "#trjitt_reflect_def: internal: not an equation {ty}"
  let pf ← rule ``Bridge.sem_of_eq #[natE o.n, o.env, o.jps, o.codeE, a, b, h, o.pf]
  return { o with r := b, pf }

/-- Raise the fuel of `o` to `m`. -/
private def lift (o : Out) (m : Nat) : ReflectM Out := do
  if o.n == m then return o
  let h := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (natE o.n) (natE m)
    (reflE boolT (mkConst ``Bool.true))
  let pf ← rule ``Bridge.sem_mono #[natE o.n, natE m, o.env, o.jps, o.codeE, o.r, h, o.pf]
  return { o with n := m, pf }

/-- Every this many binders the proof below is closed off as an auxiliary theorem over the
    variables in scope. A proof under a binder is abstracted over it (by the reflector) and
    instantiated (by the kernel) once per enclosing binder, so without the cut both costs grow
    with the square of the program's depth; with it, with the depth times this constant. -/
private def sealEvery : Nat := 16

/-- At every `sealEvery`-th binder, replace the proof of `o` by an auxiliary theorem applied to
    the local variables. -/
private def sealIfDeep (ctx : Ctx) (o : Out) : ReflectM Out := do
  if ctx.depth % sealEvery != 0 then return o
  let st ← get
  set { st with auxNext := st.auxNext + 1 }
  let name := st.auxBase ++ Name.mkSimple s!"sem_aux_{st.auxNext}"
  let fvars := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.toExpr
  let ty ← mkForallFVars fvars (← inferType o.pf)
  let value ← mkLambdaFVars fvars o.pf
  addDecl <| .thmDecl { name, levelParams := [], type := ty, value }
  return { o with pf := mkAppN (mkConst name) fvars }

/-- The related term from the type of a proof `Sem rel n env jps code r`. -/
private def relatedOf (pf : Expr) : MetaM Expr := do
  return (← inferType pf).appArg!

private def decInst (P : Expr) : MetaM Expr := do
  match ← synthInstance? (mkApp (mkConst ``Decidable) P) with
  | some i => return i
  | none => return mkApp (mkConst ``Classical.propDecidable) P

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

/-- A concrete `UInt64` literal (`OfNat.ofNat`, `UInt64.ofNat`, `UInt64.ofBitVec (BitVec.ofNat 64 n)`). -/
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

private def u64LitArg (v : UInt64) (litE : Expr) : Arg :=
  { arg := .litU64 v, e := mkApp (mkConst ``LcnfArg.litU64) litE, val := litE }

private def mkU64Lit (n : Nat) : MetaM Expr := mkNumeral u64T n

private def extractMemWidth (e : Expr) : MetaM MemWidth := do
  let e ← whnf e
  match e.constName? with
  | some ``Trjitt.Sbpf.MemWidth.b1 => return .b1
  | some ``Trjitt.Sbpf.MemWidth.b2 => return .b2
  | some ``Trjitt.Sbpf.MemWidth.b4 => return .b4
  | some ``Trjitt.Sbpf.MemWidth.b8 => return .b8
  | _ => throwError m!"#trjitt_reflect_def: expected concrete `MemWidth`, got `{e}`"

/-- `e` with the arguments at the given positions replaced. -/
private def setArgs (e : Expr) (ps : List (Nat × Expr)) : Expr :=
  let args := e.getAppArgs
  if ps.all (fun (i, v) => args[i]! == v) then e
  else mkAppN e.getAppFn (ps.foldl (fun a (i, v) => a.set! i v) args)

/-- A binary `UInt64` operation with the positions of its two operands. -/
private def matchU64BinOp? (e : Expr) : MetaM (Option (LcnfPrimOp × Nat × Nat)) := do
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  let some name := fn.constName? | return none
  let check2 (op : LcnfPrimOp) : MetaM (Option (LcnfPrimOp × Nat × Nat)) := do
    if args.size == 2 then return some (op, 0, 1) else return none
  let checkTypeclass (op : LcnfPrimOp) (arity : Nat) : MetaM (Option (LcnfPrimOp × Nat × Nat)) := do
    if args.size == arity then
      let a := args[arity - 2]!
      let b := args[arity - 1]!
      if (← isUInt64Type (← inferType a)) && (← isUInt64Type (← inferType b)) then
        return some (op, arity - 2, arity - 1)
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

/-- A concrete signed `Int16` literal. -/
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

/-- How a memory address was split into base and displacement. -/
private inductive AddrSplit where
  /-- `effMemAddr base off` written out, with the offset term. -/
  | eff (offE : Expr)
  /-- `base + k` (`0 < k < 32768`), with the position of `base`. -/
  | add (k : Nat) (iBase : Nat)
  /-- `base - k` (`0 < k ≤ 32768`), with the position of `base`. -/
  | sub (k : Nat) (iBase : Nat)
  /-- Any other address, displacement `0`. -/
  | whole

/-- Split an address into a base and a signed 16-bit displacement. -/
private def splitMemAddrOffset (addrExpr : Expr) : MetaM (Expr × Int16 × AddrSplit) := do
  let e := addrExpr.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Trjitt.Lcnf.effMemAddr && args.size == 2 then
    if let some off := extractInt16Lit? args[1]! then
      return (args[0]!, off, .eff args[1]!)
  if let some (op, iL, iR) ← matchU64BinOp? e then
    if let some k := extractU64Lit? args[iR]! then
      match op with
      | .add64 =>
        if 0 < k.toNat && k.toNat < 32768 then
          return (args[iL]!, Int16.ofNat k.toNat, .add k.toNat iL)
      | .sub64 =>
        if 0 < k.toNat && k.toNat ≤ 32768 then
          return (args[iL]!, -(Int16.ofNat k.toNat), .sub k.toNat iL)
      | _ => pure ()
  return (addrExpr, 0, .whole)

/-- How a comparison is written: as a proposition or as a `Bool`. -/
private inductive CmpForm where
  | prop
  | bool
  deriving DecidableEq

/-- A comparison of two `UInt64`s: the `JmpCond` it compiles to, its operands, and the
    comparison rebuilt over other operands. -/
private structure CmpMatch where
  jcc     : JmpCond
  form    : CmpForm
  lhs     : Expr
  rhs     : Expr
  rebuild : Expr → Expr → Expr

/-- Recognize a comparison of two `UInt64`s (`=`, `≠`, `<`, `≤`, `>`, `≥` as propositions;
    `==`, `!=` as `Bool`s; `(x &&& y) ≠ 0` and `(x &&& y) != 0` as the `set` test). -/
private def matchU64Cmp? (e : Expr) : MetaM (Option CmpMatch) := do
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  let some name := fn.constName? | return none
  let both (i j : Nat) : MetaM Bool := do
    return (← isUInt64Type (← inferType args[i]!)) && (← isUInt64Type (← inferType args[j]!))
  let simple (jcc : JmpCond) (form : CmpForm) (i j : Nat) : MetaM (Option CmpMatch) := do
    if args.size > j && (← both i j) then
      return some { jcc, form, lhs := args[i]!, rhs := args[j]!,
                    rebuild := fun a b => setArgs e [(i, a), (j, b)] }
    return none
  -- `(x &&& y) ≠ 0` / `(x &&& y) != 0`, else plain `≠` / `!=`
  let neOrSet (form : CmpForm) (i j : Nat) : MetaM (Option CmpMatch) := do
    if args.size > j && (← both i j) then
      if extractU64Lit? args[j]! == some 0 then
        let andE := args[i]!.consumeMData
        if let some (.and64, iL, iR) ← matchU64BinOp? andE then
          let aargs := andE.getAppArgs
          return some { jcc := .set, form, lhs := aargs[iL]!, rhs := aargs[iR]!,
                        rebuild := fun a b => setArgs e [(i, setArgs andE [(iL, a), (iR, b)])] }
      return some { jcc := .ne, form, lhs := args[i]!, rhs := args[j]!,
                    rebuild := fun a b => setArgs e [(i, a), (j, b)] }
    return none
  match name with
  | ``Eq    => if args.size == 3 then simple .eq .prop 1 2 else return none
  | ``Ne    => if args.size == 3 then neOrSet .prop 1 2 else return none
  | ``LT.lt => if args.size == 4 then simple .lt .prop 2 3 else return none
  | ``LE.le => if args.size == 4 then simple .le .prop 2 3 else return none
  | ``GT.gt => if args.size == 4 then simple .gt .prop 2 3 else return none
  | ``GE.ge => if args.size == 4 then simple .ge .prop 2 3 else return none
  | ``BEq.beq => if args.size == 4 then simple .eq .bool 2 3 else return none
  | ``bne     => if args.size == 4 then neOrSet .bool 2 3 else return none
  | _ => return none

/-- `evalJcc64 jcc a b = true ↔ P` for a comparison written as the proposition `P`. -/
private def jccIffLemma : JmpCond → Option Name
  | .eq => some ``Bridge.jcc_eq_iff | .ne => some ``Bridge.jcc_ne_iff
  | .lt => some ``Bridge.jcc_lt_iff | .le => some ``Bridge.jcc_le_iff
  | .gt => some ``Bridge.jcc_gt_iff | .ge => some ``Bridge.jcc_ge_iff
  | .set => some ``Bridge.jcc_set_iff
  | _ => none

/-- `evalJcc64 jcc a b = decide P` for a comparison written as the proposition `P`. -/
private def jccDecideLemma : JmpCond → Option Name
  | .eq => some ``Bridge.jcc_eq_decide | .ne => some ``Bridge.jcc_ne_decide
  | .lt => some ``Bridge.jcc_lt_decide | .le => some ``Bridge.jcc_le_decide
  | .gt => some ``Bridge.jcc_gt_decide | .ge => some ``Bridge.jcc_ge_decide
  | _ => none

/-- The `{0, 1}`-valued primitive of a comparison (`.set` has none: it is `and64` then
    `cmpNe 0`). -/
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

/-- Unfold a generated `match_N` application into its `Option.casesOn` / `Bool.casesOn`. -/
private def unfoldMatcherIfNeeded (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let some name := e.getAppFn.constName? | return e
  if ← Meta.isMatcher name then
    let e' ← Meta.deltaExpand e (fun n => n == name)
    return e'.headBeta.consumeMData
  return e

private abbrev FVarMap := Std.HashMap FVarId ReflectedBinding

/-- `memExpr` must be the memory of the live generation `liveGen`. -/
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

/-! #### Emitting one node with its rule -/

/-- `letVal id := op l r; body` where `body` is emitted by `k`, and `res` is the Lean value of
    the result with `hop : evalPrimOp op l.val r.val = some res`. -/
private def emitPrim (ctx : Ctx) (op : LcnfPrimOp) (l r : Arg) (res hop : Expr) (tok : Nat)
    (k : Cont) : ReflectM Out := do
  let id ← freshVar
  let o ← k (varArg id res) tok (ctx.setU64 id res)
  let rhsE := mkApp3 (mkConst ``LcnfLetRhs.primOp) (primOpE op) l.e r.e
  let codeE := mkApp3 (mkConst ``LcnfCode.letVal) (paramE id .many) rhsE o.codeE
  let pf ← rule ``Bridge.sem_letVal_prim #[natE o.n, ctx.envE, ctx.jpsE, natE id, primOpE op, l.e,
    r.e, o.codeE, l.val, r.val, res, o.r, someReflE u64T l.val, someReflE u64T r.val, hop, o.pf]
  return { code := .letVal ⟨id, .many⟩ (.primOp op l.arg r.arg) o.code, codeE, n := o.n + 1,
           r := o.r, pf, env := ctx.envE, jps := ctx.jpsE }

/-- A comparison as a `{0, 1}` value `b2u B`, where `hx : evalJcc64 jcc l.val r.val = B`. -/
private def emitCmpScalar (ctx : Ctx) (jcc : JmpCond) (l r : Arg) (B : Expr)
    (hxOf : Expr → Expr → Expr) (tok : Nat) (k : Cont) : ReflectM Out := do
  let zero ← mkU64Lit 0
  match jmpCondToPrimOp? jcc with
  | some op =>
    let hop := mkAppN (mkConst ``Bridge.evalPrimOp_cmp_b2u) #[primOpE op, jmpCondE jcc,
      reflE (mkApp (mkConst ``Option [0]) (mkConst ``JmpCond)) (someE (mkConst ``JmpCond) (jmpCondE jcc)),
      l.val, r.val, B, hxOf l.val r.val]
    emitPrim ctx op l r (b2uE B) hop tok fun a tok' ctx' => k { a with bool := B } tok' ctx'
  | none =>
    -- `.set`: `mask := l &&& r`, then `mask != 0`
    let maskV ← mkAppM ``HAnd.hAnd #[l.val, r.val]
    emitPrim ctx .and64 l r maskV (someReflE u64T maskV) tok fun m tok1 ctx1 => do
      let hop := mkAppN (mkConst ``Bridge.evalPrimOp_cmp_b2u) #[primOpE .cmpNe, jmpCondE .ne,
        reflE (mkApp (mkConst ``Option [0]) (mkConst ``JmpCond)) (someE (mkConst ``JmpCond) (jmpCondE .ne)),
        m.val, zero, B, hxOf m.val zero]
      emitPrim ctx1 .cmpNe m (u64LitArg 0 zero) (b2uE B) hop tok1 fun a tok' ctx' =>
        k { a with bool := B } tok' ctx'

/-- `ifCond jcc l r t e`, related to `@ite α P inst t.r e.r` given `hc : evalJcc64 .. ↔ P`. -/
private def emitIf (ctx : Ctx) (jcc : JmpCond) (l r : Arg) (P inst hc : Expr) (oT oE : Out) :
    ReflectM Out := do
  let n := max oT.n oE.n
  let oT ← lift oT n
  let oE ← lift oE n
  let pf ← rule ``Bridge.sem_ifCond #[natE n, ctx.envE, ctx.jpsE, jmpCondE jcc, l.e, r.e, oT.codeE,
    oE.codeE, l.val, r.val, P, inst, oT.r, oE.r, someReflE u64T l.val, someReflE u64T r.val, hc,
    oT.pf, oE.pf]
  let codeE := mkAppN (mkConst ``LcnfCode.ifCond) #[jmpCondE jcc, l.e, r.e, oT.codeE, oE.codeE]
  return { code := .ifCond jcc l.arg r.arg oT.code oE.code, codeE, n := n + 1,
           r := iteE (← get).alpha P inst oT.r oE.r, pf, env := ctx.envE, jps := ctx.jpsE }

/-- The memory held by token `tok`. -/
private def tokMem (ctx : Ctx) (tok : Nat) : ReflectM Expr := do
  match ctx.toks.get? tok with
  | some m => return m
  | none => throwError "#trjitt_reflect_def: internal: no memory for token {tok}"

/-! #### Leaves -/

private def leafRet (rv : Arg) (tok : Nat) (ctx : Ctx) : ReflectM Out := do
  let st ← get
  let m ← tokMem ctx tok
  let (a, h) ← match st.retKind with
    | .u64 => pure (rv.val, reflE outT (okE rv.val m))
    | .optionU64 => pure (someE u64T rv.val, reflE outT (okE rv.val m))
    | .optionState =>
      pure (someE (mkApp2 (mkConst ``Prod [0, 0]) u64T memT)
          (mkApp4 (mkConst ``Prod.mk [0, 0]) u64T memT rv.val m), mkApp2 st.hRet rv.val m)
    | .lcnfOutcome => pure (okE rv.val m, reflE outT (okE rv.val m))
  let pf ← rule ``Bridge.sem_ret #[ctx.envE, ctx.jpsE, rv.e, varE tok, rv.val, m, a,
    someReflE u64T rv.val, someReflE memT m, h]
  return { code := .ret rv.arg (.var tok), codeE := mkApp2 (mkConst ``LcnfCode.ret) rv.e (varE tok),
           n := 1, r := a, pf, env := ctx.envE, jps := ctx.jpsE }

private def leafAbort (c : UInt64) (cE : Expr) (tok : Nat) (ctx : Ctx) : ReflectM Out := do
  let st ← get
  let m ← tokMem ctx tok
  let (a, h) ← match st.retKind with
    | .optionU64 => pure (noneE u64T, reflE outT (abortE cE m))
    | .optionState => pure (noneE (mkApp2 (mkConst ``Prod [0, 0]) u64T memT), mkApp st.hNone m)
    | .lcnfOutcome => pure (abortE cE m, reflE outT (abortE cE m))
    | .u64 => throwError "#trjitt_reflect_def: internal: abort in a `UInt64` definition"
  let pf ← rule ``Bridge.sem_abort #[ctx.envE, ctx.jpsE, cE, varE tok, m, a, someReflE memT m, h]
  return { code := .abortWith c (.var tok),
           codeE := mkApp2 (mkConst ``LcnfCode.abortWith) cE (varE tok),
           n := 1, r := a, pf, env := ctx.envE, jps := ctx.jpsE }

/-- The value and leaf fact for the failure arm of a load or store. -/
private def trapArm : ReflectM (Expr × Expr) := do
  let st ← get
  match st.retKind with
  | .optionState => return (noneE (mkApp2 (mkConst ``Prod [0, 0]) u64T memT), st.hTrap)
  | .lcnfOutcome => return (trapAvE, reflE outT trapAvE)
  | _ => throwError "#trjitt_reflect_def: a `GuestMem` load or store needs an `Option (UInt64 × GuestMem)` or `LcnfOutcome` result"

/-- `.trap .divByZeroOrOverflow`, emitted as a checked division of `0` by `0`. -/
private def leafDivTrap (tok : Nat) (ctx : Ctx) : ReflectM Out := do
  let zero ← mkU64Lit 0
  let z := u64LitArg 0 zero
  let tmp ← freshVar
  let retE := mkApp2 (mkConst ``LcnfCode.ret) (varE tmp) (varE tok)
  let rhsE := mkApp3 (mkConst ``LcnfLetRhs.primOp) (primOpE .udiv64Checked) z.e z.e
  let pf ← rule ``Bridge.sem_letVal_prim_trap #[ctx.envE, ctx.jpsE, natE tmp, primOpE .udiv64Checked,
    z.e, z.e, retE, zero, zero, trapDivE, someReflE u64T zero, someReflE u64T zero,
    reflE (mkApp (mkConst ``Option [0]) u64T) (noneE u64T), reflE outT trapDivE]
  return { code := .letVal ⟨tmp, .many⟩ (.primOp .udiv64Checked z.arg z.arg) (.ret (.var tmp) (.var tok)),
           codeE := mkApp3 (mkConst ``LcnfCode.letVal) (paramE tmp .many) rhsE retE,
           n := 1, r := trapDivE, pf, env := ctx.envE, jps := ctx.jpsE }

/-- Run `k`, keeping the related term of the first `Out` it returns in `ref`. -/
private def recording (ref : IO.Ref (Option Expr)) (k : Nat → Ctx → ReflectM Out) :
    Nat → Ctx → ReflectM Out := fun tok ctx => do
  let o ← k tok ctx
  if (← ref.get).isNone then ref.set (some o.r)
  return o

private def recorded (ref : IO.Ref (Option Expr)) (fallback : Expr) : ReflectM Expr := do
  return (← ref.get).getD fallback

/-- Emit a join point `jpId [res, tok]` whose body is `cont` applied to the joined value, and a
    body built by `mkBody` from the jump continuation; `finish G oB` returns the equation from
    the body's related term to `G e`. -/
private def withJoin (curTok : Nat) (ctx : Ctx) (cont : Cont)
    (mkBody : Ctx → Cont → ReflectM Out) (finish : Expr → Out → ReflectM Expr) : ReflectM Out := do
  let jpId ← freshJp
  let resId ← freshVar
  let tokJp ← freshVar
  let memE ← tokMem ctx curTok
  let ps : List LcnfParam := [⟨resId, .many⟩, ⟨tokJp, .one⟩]
  let psE := paramsE ps
  let (G, hK, oK) ← withLocalDeclD `v u64T fun v => do
    let envJ := setE (setE ctx.envE resId (u64V v)) tokJp (memV memE)
    let ctxJ : Ctx := { envE := envJ, jpsE := ctx.jpsE, toks := ctx.toks.insert tokJp memE,
                        depth := ctx.depth + 1 }
    let oK ← sealIfDeep ctxJ (← cont (varArg resId v) tokJp ctxJ)
    return (← mkLambdaFVars #[v] oK.r, ← mkLambdaFVars #[v] oK.pf, oK)
  let entryE := mkAppN (mkConst ``LcnfJpEntry.mk)
    #[natE jpId, psE, ctx.envE, oK.codeE, mkConst ``Bool.false]
  let jpsB := mkApp3 (mkConst ``List.cons [0]) (mkConst ``LcnfJpEntry) entryE ctx.jpsE
  let ctxB : Ctx := { ctx with jpsE := jpsB }
  let jmpCont : Cont := fun a t ctxJ => do
    let m ← tokMem ctxJ t
    let env' := setE (setE ctx.envE resId (u64V a.val)) tokJp (memV m)
    let argsE := listE (mkConst ``LcnfArg) [a.e, varE t]
    let pairT := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``LcnfJpEntry) (mkConst ``LcnfJpEnv)
    let hf := someReflE pairT (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``LcnfJpEntry)
      (mkConst ``LcnfJpEnv) entryE ctx.jpsE)
    let r := mkApp G a.val
    let pf ← rule ``Bridge.sem_jmp #[natE oK.n, ctxJ.envE, ctxJ.jpsE, natE jpId, argsE, entryE,
      ctx.jpsE, env', r, hf, reflE boolT (mkConst ``Bool.false), someReflE (mkConst ``LcnfEnv) env',
      mkApp hK a.val]
    return { code := .jmp jpId [a.arg, .var t], codeE := mkApp2 (mkConst ``LcnfCode.jmp) (natE jpId) argsE,
             n := oK.n + 1, r, pf, env := ctxJ.envE, jps := ctxJ.jpsE }
  let oB ← mkBody ctxB jmpCont
  let oB ← convert oB (← finish G oB)
  let pf ← rule ``Bridge.sem_jpDecl #[natE oB.n, ctx.envE, ctx.jpsE, natE jpId, psE, oK.codeE,
    oB.codeE, oB.r, oB.pf]
  return { code := .jpDecl jpId ps oK.code oB.code,
           codeE := mkAppN (mkConst ``LcnfCode.jpDecl) #[natE jpId, psE, oK.codeE, oB.codeE],
           n := oB.n + 1, r := oB.r, pf, env := ctx.envE, jps := ctx.jpsE }

mutual
/-- Reflect a `UInt64` expression in continuation-passing style: emit the code computing it,
    then the code `cont` emits for its value. -/
private partial def reflectU64 (e : Expr) (env : FVarMap) (liveGen curTok : Nat) (ctx : Ctx)
    (cont : Cont) : ReflectM Out := do
  let e ← unfoldMatcherIfNeeded e
  if let some v := extractU64Lit? e then
    return ← cont (u64LitArg v e) curTok ctx
  match e with
  | .fvar fid =>
    match env.get? fid with
    | some (.scalar a) => cont a curTok ctx
    | _ => throwError m!"#trjitt_reflect_def: unsupported or non-scalar `UInt64` variable `{e}`"
  | .letE name ty val body _ =>
    reflectLet name ty val body env liveGen curTok ctx (fun env' gen' tok' ctx' body' =>
      reflectU64 body' env' gen' tok' ctx' cont)
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env liveGen curTok ctx (fun env' gen' tok' ctx' body' =>
      reflectU64 body' env' gen' tok' ctx' cont)
  | _ =>
    if let some (op, iL, iR) ← matchU64BinOp? e then
      let args := e.getAppArgs
      reflectU64 args[iL]! env liveGen curTok ctx fun aL tok1 ctx1 =>
        reflectU64 args[iR]! env liveGen tok1 ctx1 fun aR tok2 ctx2 => do
          let res := setArgs e [(iL, aL.val), (iR, aR.val)]
          let hop := match op with
            | .shl64 => mkApp2 (mkConst ``Bridge.shl_mask) aL.val aR.val
            | .shr64 => mkApp2 (mkConst ``Bridge.shr_mask) aL.val aR.val
            | _ => someReflE u64T res
          emitPrim ctx2 op aL aR res hop tok2 cont
    else
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn.constName? with
      | some ``ite =>
        if args.size == 5 then
          reflectU64Branch e env liveGen curTok ctx cont
        else throwError m!"#trjitt_reflect_def: unexpected `ite` arity in `{e}`"
      | some ``dite =>
        if args.size == 5 then
          reflectU64Branch e env liveGen curTok ctx cont
        else throwError m!"#trjitt_reflect_def: unexpected `dite` arity in `{e}`"
      | some ``cond =>
        if args.size == 4 then
          reflectU64Branch e env liveGen curTok ctx cont
        else throwError m!"#trjitt_reflect_def: unexpected `cond` arity in `{e}`"
      | some ``Bool.casesOn =>
        if args.size == 4 then
          reflectU64Branch e env liveGen curTok ctx cont
        else throwError m!"#trjitt_reflect_def: unexpected `Bool.casesOn` arity in `{e}`"
      | _ =>
        throwError m!"#trjitt_reflect_def: unsupported `UInt64` expression `{e}`"

/-- A `UInt64`-valued `ite`, `dite` (whose branches do not use the proof), `cond` or
    `Bool.casesOn` in a non-tail position: a join point taking the value, entered from both
    branches. -/
private partial def reflectU64Branch (e : Expr) (env : FVarMap) (liveGen curTok : Nat) (ctx : Ctx)
    (cont : Cont) : ReflectM Out := do
  let args := e.getAppArgs
  let alpha := (← get).alpha
  withJoin curTok ctx cont
    (fun ctxB jmpCont => do
      match e.getAppFn.constName? with
      | some ``ite =>
        let (o, _, _) ← reflectPropBranch args[1]! args[2]! env liveGen curTok ctxB
          (fun tok c => reflectU64 args[3]! env liveGen tok c jmpCont)
          (fun tok c => reflectU64 args[4]! env liveGen tok c jmpCont)
        return o
      | some ``dite =>
        let some t := lamBodyIndep? args[3]!
          | throwError m!"#trjitt_reflect_def: a `UInt64` `if h : ..` whose branches use `h` is not supported: `{e}`"
        let some f := lamBodyIndep? args[4]!
          | throwError m!"#trjitt_reflect_def: a `UInt64` `if h : ..` whose branches use `h` is not supported: `{e}`"
        let (o, _, _) ← reflectPropBranch args[1]! args[2]! env liveGen curTok ctxB
          (fun tok c => erasedBinder tok c fun tok' c' => reflectU64 t env liveGen tok' c' jmpCont)
          (fun tok c => erasedBinder tok c fun tok' c' => reflectU64 f env liveGen tok' c' jmpCont)
        return o
      | some ``cond =>
        let (o, _, _) ← reflectBoolBranch args[1]! env liveGen curTok ctxB
          (fun tok c => reflectU64 args[2]! env liveGen tok c jmpCont)
          (fun tok c => reflectU64 args[3]! env liveGen tok c jmpCont)
        return o
      | _ =>
        -- `Bool.casesOn motive b falseCase trueCase`
        let (o, _, _) ← reflectBoolBranch args[1]! env liveGen curTok ctxB
          (fun tok c => reflectU64 args[3]! env liveGen tok c jmpCont)
          (fun tok c => reflectU64 args[2]! env liveGen tok c jmpCont)
        return o)
    (fun G _ => do
      match e.getAppFn.constName? with
      | some ``ite =>
        return mkAppN (mkConst ``Bridge.apply_ite_val) #[alpha, G, args[1]!, args[2]!, args[2]!,
          args[3]!, args[4]!]
      | some ``dite =>
        let t := (lamBodyIndep? args[3]!).get!
        let f := (lamBodyIndep? args[4]!).get!
        return mkAppN (mkConst ``Bridge.apply_ite_val) #[alpha, G, args[1]!, args[2]!, args[2]!, t, f]
      | some ``cond =>
        return mkAppN (mkConst ``Bridge.apply_cond_val) #[alpha, G, args[1]!,
          decEqTrueE args[1]!, args[2]!, args[3]!]
      | _ =>
        return mkAppN (mkConst ``Bridge.apply_boolCasesOn_val) #[alpha, G, args[1]!,
          decEqTrueE args[1]!, args[3]!, args[2]!])

/-- The body of `fun h => body` when `body` does not use `h`. -/
private partial def lamBodyIndep? (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .lam _ _ body _ => if body.hasLooseBVar 0 then none else some body
  | _ => none

/-- The erased binding of a branch's proof: `letVal pid : .zero := erasedProof`. -/
private partial def erasedBinder (tok : Nat) (ctx : Ctx) (k : Nat → Ctx → ReflectM Out) :
    ReflectM Out := do
  let pid ← freshVar
  let o ← k tok { ctx with envE := setE ctx.envE pid erasedV }
  let pf ← rule ``Bridge.sem_letVal_erased #[natE o.n, ctx.envE, ctx.jpsE, natE pid, o.codeE, o.r, o.pf]
  return { code := .letVal ⟨pid, .zero⟩ .erasedProof o.code,
           codeE := mkApp3 (mkConst ``LcnfCode.letVal) (paramE pid .zero)
             (mkConst ``LcnfLetRhs.erasedProof) o.codeE,
           n := o.n + 1, r := o.r, pf, env := ctx.envE, jps := ctx.jpsE }

/-- Reflect a `Bool` as a `{0, 1}` scalar; `cont` receives an `Arg` with `val = b2u B` and
    `bool = B`. -/
private partial def reflectBoolAsScalar (e : Expr) (env : FVarMap) (liveGen curTok : Nat) (ctx : Ctx)
    (cont : Cont) : ReflectM Out := do
  let e ← unfoldMatcherIfNeeded e
  match e with
  | .fvar fid =>
    match env.get? fid with
    | some (.boolScalar a) => cont a curTok ctx
    | _ => throwError m!"#trjitt_reflect_def: unsupported `Bool` variable `{e}`"
  | .letE name ty val body _ =>
    reflectLet name ty val body env liveGen curTok ctx (fun env' gen' tok' ctx' body' =>
      reflectBoolAsScalar body' env' gen' tok' ctx' cont)
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env liveGen curTok ctx (fun env' gen' tok' ctx' body' =>
      reflectBoolAsScalar body' env' gen' tok' ctx' cont)
  | _ =>
    if e.isConstOf ``Bool.true || e.isConstOf ``Bool.false then
      let isT := e.isConstOf ``Bool.true
      let litE ← mkU64Lit (if isT then 1 else 0)
      return ← cont { arg := .litU64 (if isT then 1 else 0), e := mkApp (mkConst ``LcnfArg.litU64) litE,
                      val := b2uE e, bool := e } curTok ctx
    if let some m ← matchU64Cmp? e then
      if m.form == .bool then
        return ← reflectU64 m.lhs env liveGen curTok ctx fun aL tok1 ctx1 =>
          reflectU64 m.rhs env liveGen tok1 ctx1 fun aR tok2 ctx2 => do
            let B := m.rebuild aL.val aR.val
            emitCmpScalar ctx2 m.jcc aL aR B (fun _ _ => reflE boolT B) tok2 cont
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn.constName? with
    | some ``Decidable.decide =>
      if args.size == 2 then
        if let some m ← matchU64Cmp? args[0]! then
          if m.form == .prop then
            return ← reflectU64 m.lhs env liveGen curTok ctx fun aL tok1 ctx1 =>
              reflectU64 m.rhs env liveGen tok1 ctx1 fun aR tok2 ctx2 => do
                let P := m.rebuild aL.val aR.val
                let inst ← if P == args[0]! then pure args[1]! else decInst P
                let B := mkApp2 (mkConst ``Decidable.decide) P inst
                -- `.set` is tested as `(l &&& r) != 0`
                let some lem := jccDecideLemma (if m.jcc == .set then .ne else m.jcc)
                  | throwError m!"#trjitt_reflect_def: unsupported comparison `{args[0]!}`"
                emitCmpScalar ctx2 m.jcc aL aR B (fun a b => mkApp3 (mkConst lem) a b inst) tok2 cont
        throwError m!"#trjitt_reflect_def: unsupported `decide` predicate `{args[0]!}`"
      else throwError m!"#trjitt_reflect_def: unexpected `decide` arity in `{e}`"
    | some ``Bool.not =>
      if args.size == 1 then
        reflectBoolAsScalar args[0]! env liveGen curTok ctx fun aB tok1 ctx1 => do
          let one ← mkU64Lit 1
          let B := mkApp (mkConst ``Bool.not) aB.bool
          emitPrim ctx1 .xor64 aB (u64LitArg 1 one) (b2uE B) (mkApp (mkConst ``Bridge.b2u_xor1) aB.bool)
            tok1 fun a tok' ctx' => cont { a with bool := B } tok' ctx'
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.not` arity in `{e}`"
    | some ``Bool.and =>
      if args.size == 2 then
        reflectBoolAsScalar args[0]! env liveGen curTok ctx fun aL tok1 ctx1 =>
          reflectBoolAsScalar args[1]! env liveGen tok1 ctx1 fun aR tok2 ctx2 => do
            let B := mkApp2 (mkConst ``Bool.and) aL.bool aR.bool
            emitPrim ctx2 .and64 aL aR (b2uE B) (mkApp2 (mkConst ``Bridge.b2u_and) aL.bool aR.bool)
              tok2 fun a tok' ctx' => cont { a with bool := B } tok' ctx'
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.and` arity in `{e}`"
    | some ``Bool.or =>
      if args.size == 2 then
        reflectBoolAsScalar args[0]! env liveGen curTok ctx fun aL tok1 ctx1 =>
          reflectBoolAsScalar args[1]! env liveGen tok1 ctx1 fun aR tok2 ctx2 => do
            let B := mkApp2 (mkConst ``Bool.or) aL.bool aR.bool
            emitPrim ctx2 .or64 aL aR (b2uE B) (mkApp2 (mkConst ``Bridge.b2u_or) aL.bool aR.bool)
              tok2 fun a tok' ctx' => cont { a with bool := B } tok' ctx'
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.or` arity in `{e}`"
    | _ =>
      throwError m!"#trjitt_reflect_def: unsupported `Bool` expression `{e}`"

/-- Branch on a `Bool` `b`. The result relates to `@ite α (b = true) _ Rt Re`, where `Rt`, `Re`
    (returned) are the related terms of the two branches. -/
private partial def reflectBoolBranch (b : Expr) (env : FVarMap) (liveGen curTok : Nat) (ctx : Ctx)
    (thenK elseK : Nat → Ctx → ReflectM Out) : ReflectM (Out × Expr × Expr) := do
  let b ← unfoldMatcherIfNeeded b
  let alpha := (← get).alpha
  let ib := decEqTrueE b
  let restate (o : Out) (rt re : Expr) : Out := { o with r := iteE alpha (eqTrueE b) ib rt re }
  if b.isConstOf ``Bool.true then
    let o ← thenK curTok ctx
    let o ← convert o (mkAppN (mkConst ``Bridge.ite_lit_true) #[alpha, ib, o.r, o.r])
    return (o, o.r, o.r)
  if b.isConstOf ``Bool.false then
    let o ← elseK curTok ctx
    let o ← convert o (mkAppN (mkConst ``Bridge.ite_lit_false) #[alpha, ib, o.r, o.r])
    return (o, o.r, o.r)
  let rtRef ← IO.mkRef none
  let reRef ← IO.mkRef none
  let thenK := recording rtRef thenK
  let elseK := recording reRef elseK
  if let some m ← matchU64Cmp? b then
    if m.form == .bool then
      let o ← reflectU64 m.lhs env liveGen curTok ctx fun aL tok1 ctx1 =>
        reflectU64 m.rhs env liveGen tok1 ctx1 fun aR tok2 ctx2 => do
          let B := m.rebuild aL.val aR.val
          let oT ← thenK tok2 ctx2
          let oE ← elseK tok2 ctx2
          emitIf ctx2 m.jcc aL aR (eqTrueE B) (decEqTrueE B) (mkApp (mkConst ``Iff.refl) (eqTrueE B))
            oT oE
      let rt ← recorded rtRef o.r
      let re ← recorded reRef o.r
      return (restate o rt re, rt, re)
  let fn := b.getAppFn
  let args := b.getAppArgs
  match fn.constName? with
  | some ``Decidable.decide =>
    if args.size == 2 then
      let (o, rt, re) ← reflectPropBranch args[0]! args[1]! env liveGen curTok ctx thenK elseK
      let o ← convert o (mkAppN (mkConst ``Bridge.ite_decide) #[alpha, args[0]!, args[1]!, args[1]!,
        ib, rt, re])
      return (o, rt, re)
    else throwError m!"#trjitt_reflect_def: unexpected `decide` arity in `{b}`"
  | some ``Bool.not =>
    if args.size == 1 then
      let x := args[0]!
      let (o, re, rt) ← reflectBoolBranch x env liveGen curTok ctx elseK thenK
      let o ← convert o (mkAppN (mkConst ``Bridge.ite_bnot) #[alpha, x, decEqTrueE x, ib, rt, re])
      return (o, rt, re)
    else throwError m!"#trjitt_reflect_def: unexpected `Bool.not` arity in `{b}`"
  | some ``Bool.and =>
    if args.size == 2 then
      let x := args[0]!
      let y := args[1]!
      let innerRef ← IO.mkRef (none : Option (Expr × Expr))
      let (o, _, _) ← reflectBoolBranch x env liveGen curTok ctx
        (fun tok c => do
          let (o2, rt, re) ← reflectBoolBranch y env liveGen tok c thenK elseK
          if (← innerRef.get).isNone then innerRef.set (some (rt, re))
          return o2)
        elseK
      let (rt, re) := (← innerRef.get).getD (← recorded rtRef o.r, ← recorded reRef o.r)
      let o ← convert o (mkAppN (mkConst ``Bridge.ite_band) #[alpha, x, y, decEqTrueE x,
        decEqTrueE y, ib, rt, re])
      return (o, rt, re)
    else throwError m!"#trjitt_reflect_def: unexpected `Bool.and` arity in `{b}`"
  | some ``Bool.or =>
    if args.size == 2 then
      let x := args[0]!
      let y := args[1]!
      let innerRef ← IO.mkRef (none : Option (Expr × Expr))
      let (o, _, _) ← reflectBoolBranch x env liveGen curTok ctx thenK
        (fun tok c => do
          let (o2, rt, re) ← reflectBoolBranch y env liveGen tok c thenK elseK
          if (← innerRef.get).isNone then innerRef.set (some (rt, re))
          return o2)
      let (rt, re) := (← innerRef.get).getD (← recorded rtRef o.r, ← recorded reRef o.r)
      let o ← convert o (mkAppN (mkConst ``Bridge.ite_bor) #[alpha, x, y, decEqTrueE x,
        decEqTrueE y, ib, rt, re])
      return (o, rt, re)
    else throwError m!"#trjitt_reflect_def: unexpected `Bool.or` arity in `{b}`"
  | _ =>
    let o ← reflectBoolAsScalar b env liveGen curTok ctx fun aB tok1 ctx1 => do
      let zero ← mkU64Lit 0
      let oT ← thenK tok1 ctx1
      let oE ← elseK tok1 ctx1
      emitIf ctx1 .ne aB (u64LitArg 0 zero) (eqTrueE aB.bool) (decEqTrueE aB.bool)
        (mkApp (mkConst ``Bridge.jcc_ne_b2u) aB.bool) oT oE
    let rt ← recorded rtRef o.r
    let re ← recorded reRef o.r
    return (restate o rt re, rt, re)

/-- Branch on a proposition `P` with instance `inst`. The result relates to
    `@ite α P inst Rt Re`, where `Rt`, `Re` (returned) are the related terms of the branches. -/
private partial def reflectPropBranch (P inst : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (ctx : Ctx) (thenK elseK : Nat → Ctx → ReflectM Out) : ReflectM (Out × Expr × Expr) := do
  let P := P.consumeMData
  let alpha := (← get).alpha
  let rtRef ← IO.mkRef none
  let reRef ← IO.mkRef none
  let thenK := recording rtRef thenK
  let elseK := recording reRef elseK
  if let some m ← matchU64Cmp? P then
    if m.form == .prop then
      let some lem := jccIffLemma m.jcc
        | throwError m!"#trjitt_reflect_def: unsupported comparison `{P}`"
      let o ← reflectU64 m.lhs env liveGen curTok ctx fun aL tok1 ctx1 =>
        reflectU64 m.rhs env liveGen tok1 ctx1 fun aR tok2 ctx2 => do
          let P' := m.rebuild aL.val aR.val
          let inst' ← if P' == P then pure inst else decInst P'
          let oT ← thenK tok2 ctx2
          let oE ← elseK tok2 ctx2
          emitIf ctx2 m.jcc aL aR P' inst' (mkApp2 (mkConst lem) aL.val aR.val) oT oE
      let rt ← recorded rtRef o.r
      let re ← recorded reRef o.r
      return ({ o with r := iteE alpha P inst rt re }, rt, re)
  let fn := P.getAppFn
  let args := P.getAppArgs
  match fn.constName? with
  | some ``Not =>
    if args.size == 1 then
      let p := args[0]!
      let ip ← decInst p
      let (o, re, rt) ← reflectPropBranch p ip env liveGen curTok ctx elseK thenK
      let o ← convert o (mkAppN (mkConst ``Bridge.ite_not) #[alpha, p, ip, inst, rt, re])
      return (o, rt, re)
    else throwError m!"#trjitt_reflect_def: unexpected `Not` arity in `{P}`"
  | some ``And =>
    if args.size == 2 then
      let p := args[0]!
      let q := args[1]!
      let ip ← decInst p
      let iq ← decInst q
      let innerRef ← IO.mkRef (none : Option (Expr × Expr))
      let (o, _, _) ← reflectPropBranch p ip env liveGen curTok ctx
        (fun tok c => do
          let (o2, rt, re) ← reflectPropBranch q iq env liveGen tok c thenK elseK
          if (← innerRef.get).isNone then innerRef.set (some (rt, re))
          return o2)
        elseK
      let (rt, re) := (← innerRef.get).getD (← recorded rtRef o.r, ← recorded reRef o.r)
      let o ← convert o (mkAppN (mkConst ``Bridge.ite_and) #[alpha, p, q, ip, iq, inst, rt, re])
      return (o, rt, re)
    else throwError m!"#trjitt_reflect_def: unexpected `And` arity in `{P}`"
  | some ``Or =>
    if args.size == 2 then
      let p := args[0]!
      let q := args[1]!
      let ip ← decInst p
      let iq ← decInst q
      let innerRef ← IO.mkRef (none : Option (Expr × Expr))
      let (o, _, _) ← reflectPropBranch p ip env liveGen curTok ctx thenK
        (fun tok c => do
          let (o2, rt, re) ← reflectPropBranch q iq env liveGen tok c thenK elseK
          if (← innerRef.get).isNone then innerRef.set (some (rt, re))
          return o2)
      let (rt, re) := (← innerRef.get).getD (← recorded rtRef o.r, ← recorded reRef o.r)
      let o ← convert o (mkAppN (mkConst ``Bridge.ite_or) #[alpha, p, q, ip, iq, inst, rt, re])
      return (o, rt, re)
    else throwError m!"#trjitt_reflect_def: unexpected `Or` arity in `{P}`"
  | some ``Eq =>
    if args.size == 3 && (← isBoolType args[0]!) then
      let l := args[1]!.consumeMData
      let r := args[2]!.consumeMData
      -- `x = true`, `x = false`, `true = x`, `false = x`
      let (x, swap, lem) :=
        if r.isConstOf ``Bool.true then (l, false, ``Bridge.ite_inst)
        else if r.isConstOf ``Bool.false then (l, true, ``Bridge.ite_eq_false)
        else if l.isConstOf ``Bool.true then (r, false, ``Bridge.ite_true_eq)
        else if l.isConstOf ``Bool.false then (r, true, ``Bridge.ite_false_eq)
        else (l, false, Name.anonymous)
      if lem.isAnonymous then
        throwError m!"#trjitt_reflect_def: unsupported `Bool` equality condition `{P}`"
      let (o, rt, re) ← if swap then
          (fun (o, a, b) => (o, b, a)) <$> reflectBoolBranch x env liveGen curTok ctx elseK thenK
        else reflectBoolBranch x env liveGen curTok ctx thenK elseK
      let h := if lem == ``Bridge.ite_inst then
          mkAppN (mkConst lem) #[alpha, eqTrueE x, decEqTrueE x, inst, rt, re]
        else mkAppN (mkConst lem) #[alpha, x, decEqTrueE x, inst, rt, re]
      return (← convert o h, rt, re)
    else
      throwError m!"#trjitt_reflect_def: unsupported equality condition `{P}`"
  | _ =>
    throwError m!"#trjitt_reflect_def: unsupported `Prop` condition `{P}`"

/-- Reflect `let name : ty := val; body`. A `UInt64` or `Bool` value becomes `letVal`, and the
    rest is proved for an arbitrary value of the bound variable, then applied to `val`; a
    variable or a `GuestMem` is substituted; an unused binding is dropped. -/
private partial def reflectLet (name : Name) (ty val body : Expr) (env : FVarMap)
    (liveGen curTok : Nat) (ctx : Ctx)
    (k : FVarMap → Nat → Nat → Ctx → Expr → ReflectM Out) : ReflectM Out := do
  -- a binding the body does not use (such as the `Unit` argument of a `match` arm) is dropped
  if !body.hasLooseBVars then
    return ← k env liveGen curTok ctx body
  if ← Meta.isProp ty then
    let pid ← freshVar
    let (f, hb, o) ← withLocalDeclD name ty fun h => do
      let ctxB := { ctx with envE := setE ctx.envE pid erasedV, depth := ctx.depth + 1 }
      let o ← sealIfDeep ctxB (← k (env.insert h.fvarId! .erased) liveGen curTok ctxB
        (body.instantiate1 h))
      return (← mkLambdaFVars #[h] o.r, ← mkLambdaFVars #[h] o.pf, o)
    let r := mkApp f val
    let pf ← rule ``Bridge.sem_letVal_erased #[natE o.n, ctx.envE, ctx.jpsE, natE pid, o.codeE, r,
      mkApp hb val]
    return { code := .letVal ⟨pid, .zero⟩ .erasedProof o.code,
             codeE := mkApp3 (mkConst ``LcnfCode.letVal) (paramE pid .zero)
               (mkConst ``LcnfLetRhs.erasedProof) o.codeE,
             n := o.n + 1, r, pf, env := ctx.envE, jps := ctx.jpsE }
  let valC := val.consumeMData
  if valC.isFVar && (env.contains valC.fvarId!) then
    -- `let x := y`: substitute (a scalar, a `Bool`, or a live `GuestMem`)
    if ← isGuestMemType ty then expectLiveMemTok env liveGen valC
    return ← k env liveGen curTok ctx (body.instantiate1 valC)
  if ← isUInt64Type ty then
    reflectU64 val env liveGen curTok ctx fun aVal tok1 ctx1 => do
      let pid ← freshVar
      let (f, hb, o) ← withLocalDeclD name ty fun x => do
        let ctxB := { ctx1.setU64 pid x with depth := ctx1.depth + 1 }
        let o ← sealIfDeep ctxB (← k (env.insert x.fvarId! (.scalar (varArg pid x))) liveGen tok1 ctxB
          (body.instantiate1 x))
        return (← mkLambdaFVars #[x] o.r, ← mkLambdaFVars #[x] o.pf, o)
      let r := mkApp f aVal.val
      let pf ← rule ``Bridge.sem_letVal_arg #[natE o.n, ctx1.envE, ctx1.jpsE, natE pid, aVal.e, o.codeE,
        aVal.val, r, someReflE u64T aVal.val, mkApp hb aVal.val]
      return { code := .letVal ⟨pid, .many⟩ (.arg aVal.arg) o.code,
               codeE := mkApp3 (mkConst ``LcnfCode.letVal) (paramE pid .many)
                 (mkApp (mkConst ``LcnfLetRhs.arg) aVal.e) o.codeE,
               n := o.n + 1, r, pf, env := ctx1.envE, jps := ctx1.jpsE }
  else if ← isBoolType ty then
    reflectBoolAsScalar val env liveGen curTok ctx fun aVal tok1 ctx1 => do
      let pid ← freshVar
      let (f, hb, o) ← withLocalDeclD name ty fun x => do
        let ctxB := { ctx1.setU64 pid (b2uE x) with depth := ctx1.depth + 1 }
        let o ← sealIfDeep ctxB (← k (env.insert x.fvarId! (.boolScalar { varArg pid (b2uE x) with bool := x }))
          liveGen tok1 ctxB (body.instantiate1 x))
        return (← mkLambdaFVars #[x] o.r, ← mkLambdaFVars #[x] o.pf, o)
      let r := mkApp f aVal.bool
      let pf ← rule ``Bridge.sem_letVal_arg #[natE o.n, ctx1.envE, ctx1.jpsE, natE pid, aVal.e, o.codeE,
        aVal.val, r, someReflE u64T aVal.val, mkApp hb aVal.bool]
      return { code := .letVal ⟨pid, .many⟩ (.arg aVal.arg) o.code,
               codeE := mkApp3 (mkConst ``LcnfCode.letVal) (paramE pid .many)
                 (mkApp (mkConst ``LcnfLetRhs.arg) aVal.e) o.codeE,
               n := o.n + 1, r, pf, env := ctx1.envE, jps := ctx1.jpsE }
  else if ← isGuestMemType ty then
    expectLiveMemTok env liveGen val
    k env liveGen curTok ctx (body.instantiate1 valC)
  else
    throwError m!"#trjitt_reflect_def: unsupported `let` binding `{name} : {ty}`"

/-- A `GuestMem.load` or `GuestMem.store` and its continuation `someLam` (from `Option.casesOn`
    with failure arm `noneArm?`, or from `Option.bind` / `Bind.bind`). -/
private partial def reflectMemOpBind (retKind : RetKind) (scrut : Expr) (noneArm? : Option Expr)
    (someLam : Expr) (env : FVarMap) (liveGen curTok : Nat) (ctx : Ctx) : ReflectM Out := do
  let scrut := scrut.consumeMData
  let sfn := scrut.getAppFn
  let sargs := scrut.getAppArgs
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
  else if retKind != .optionState then
    throwError m!"#trjitt_reflect_def: `do`-notation over `GuestMem` needs an `Option (UInt64 × GuestMem)` result (its failure is `none`, which stands for the trap)"
  let (aNone, hNone) ← trapArm
  -- the address as the definition writes it, over the base's value, and `effMemAddr base off = addr`
  let addrOf (addrExpr baseV : Expr) (split : AddrSplit) : MetaM (Expr × Expr × Expr) := do
    match split with
    | .eff offE =>
      let a := mkApp2 (mkConst ``Trjitt.Lcnf.effMemAddr) baseV offE
      return (offE, a, reflE u64T a)
    | .add k iB =>
      let offE ← mkNumeral (mkConst ``Int16) k
      return (offE, setArgs addrExpr.consumeMData [(iB, baseV)],
        mkApp3 (mkConst ``Bridge.effMemAddr_ofNat) baseV (natE k) (reflE boolT (mkConst ``Bool.true)))
    | .sub k iB =>
      let offE ← mkAppM ``Neg.neg #[← mkNumeral (mkConst ``Int16) k]
      return (offE, setArgs addrExpr.consumeMData [(iB, baseV)],
        mkApp3 (mkConst ``Bridge.effMemAddr_neg_ofNat) baseV (natE k) (reflE boolT (mkConst ``Bool.true)))
    | .whole =>
      let offE ← mkNumeral (mkConst ``Int16) 0
      return (offE, baseV, mkApp (mkConst ``Bridge.effMemAddr_zero) baseV)
  if sfn.isConstOf ``Trjitt.Sbpf.GuestMem.load && sargs.size == 3 then
    let memExpr := sargs[0]!
    let w ← extractMemWidth sargs[1]!
    let addrExpr := sargs[2]!
    expectLiveMemTok env liveGen memExpr
    let (baseExpr, memOff, split) ← splitMemAddrOffset addrExpr
    reflectU64 baseExpr env liveGen curTok ctx fun aB tok1 ctx1 => do
      let m ← tokMem ctx1 tok1
      let (offE, addrL, heff) ← addrOf addrExpr aB.val split
      let valId ← freshVar
      let tokOut ← freshVar
      let .lam vName vDom vBody _ := someLam.consumeMData
        | throwError m!"#trjitt_reflect_def: expected lambda after `GuestMem.load`, got `{someLam}`"
      let (kE, hs, o) ← withLocalDeclD vName vDom fun v => do
        let ctxB : Ctx := { ctx1 with
          envE := setE (setE ctx1.envE valId (u64V v)) tokOut (memV m),
          toks := ctx1.toks.insert tokOut m, depth := ctx1.depth + 1 }
        let o ← sealIfDeep ctxB (← reflectTail retKind (vBody.instantiate1 v)
          (env.insert v.fvarId! (.scalar (varArg valId v))) liveGen tokOut ctxB)
        return (← mkLambdaFVars #[v] o.r, ← mkLambdaFVars #[v] o.pf, o)
      let codeE := mkAppN (mkConst ``LcnfCode.letMemLoad) #[paramE valId .many, paramE tokOut .one,
        memWidthE w, aB.e, offE, varE tok1, o.codeE]
      let pf ← rule ``Bridge.sem_load #[natE o.n, ctx1.envE, ctx1.jpsE, natE valId, natE tokOut,
        memWidthE w, aB.e, offE, varE tok1, o.codeE, aB.val, m, addrL, aNone, kE,
        someReflE u64T aB.val, someReflE memT m, heff, hNone, hs]
      return { code := .letMemLoad ⟨valId, .many⟩ ⟨tokOut, .one⟩ w aB.arg memOff (.var tok1) o.code,
               codeE, n := o.n + 1, r := ← relatedOf pf, pf, env := ctx1.envE, jps := ctx1.jpsE }
  else if sfn.isConstOf ``Trjitt.Sbpf.GuestMem.store && sargs.size == 4 then
    let memExpr := sargs[0]!
    let w ← extractMemWidth sargs[1]!
    let addrExpr := sargs[2]!
    let valExpr := sargs[3]!
    expectLiveMemTok env liveGen memExpr
    let (baseExpr, memOff, split) ← splitMemAddrOffset addrExpr
    reflectU64 baseExpr env liveGen curTok ctx fun aB tok1 ctx1 =>
      reflectU64 valExpr env liveGen tok1 ctx1 fun aV tok2 ctx2 => do
        let m ← tokMem ctx2 tok2
        let (offE, addrL, heff) ← addrOf addrExpr aB.val split
        let tokOut ← freshVar
        let nextGen := liveGen + 1
        let .lam mName mDom mBody _ := someLam.consumeMData
          | throwError m!"#trjitt_reflect_def: expected lambda after `GuestMem.store`, got `{someLam}`"
        let (kE, hs, o) ← withLocalDeclD mName mDom fun m' => do
          let ctxB : Ctx := { ctx2 with
            envE := setE ctx2.envE tokOut (memV m'),
            toks := ctx2.toks.insert tokOut m', depth := ctx2.depth + 1 }
          let o ← sealIfDeep ctxB (← reflectTail retKind (mBody.instantiate1 m')
            (env.insert m'.fvarId! (.memVar nextGen)) nextGen tokOut ctxB)
          return (← mkLambdaFVars #[m'] o.r, ← mkLambdaFVars #[m'] o.pf, o)
        let codeE := mkAppN (mkConst ``LcnfCode.letMemStore) #[paramE tokOut .one, memWidthE w, aB.e,
          offE, aV.e, varE tok2, o.codeE]
        let pf ← rule ``Bridge.sem_store #[natE o.n, ctx2.envE, ctx2.jpsE, natE tokOut, memWidthE w,
          aB.e, offE, aV.e, varE tok2, o.codeE, aB.val, aV.val, m, addrL, aNone, kE,
          someReflE u64T aB.val, someReflE u64T aV.val, someReflE memT m, heff, hNone, hs]
        return { code := .letMemStore ⟨tokOut, .one⟩ w aB.arg memOff aV.arg (.var tok2) o.code,
                 codeE, n := o.n + 1, r := ← relatedOf pf, pf, env := ctx2.envE, jps := ctx2.jpsE }
  else
    throwError m!"#trjitt_reflect_def: unsupported `Option` scrutinee `{scrut}` (expected `GuestMem.load` or `GuestMem.store`)"

/-- `if h : P then a h else b h` whose branches use `h`, for a comparison `P`. -/
private partial def reflectDepIte (retKind : RetKind) (e : Expr) (env : FVarMap) (liveGen curTok : Nat)
    (ctx : Ctx) : ReflectM Out := do
  let args := e.getAppArgs
  let P := args[1]!.consumeMData
  let inst := args[2]!
  let some m ← matchU64Cmp? P
    | throwError m!"#trjitt_reflect_def: `if h : {P}` whose branches use `h` needs a comparison of two `UInt64`s as its condition"
  let some lem := jccIffLemma m.jcc
    | throwError m!"#trjitt_reflect_def: unsupported comparison `{P}`"
  if m.form != .prop then
    throwError m!"#trjitt_reflect_def: unsupported condition `{P}`"
  reflectU64 m.lhs env liveGen curTok ctx fun aL tok1 ctx1 =>
    reflectU64 m.rhs env liveGen tok1 ctx1 fun aR tok2 ctx2 => do
      unless m.rebuild aL.val aR.val == P do
        throwError m!"#trjitt_reflect_def: `if h : {P}` whose branches use `h` needs operands that are variables or literals"
      let branch (lam : Expr) (hTy : Expr) : ReflectM (Expr × Expr × Out) := do
        let .lam hName _ hBody _ := lam.consumeMData
          | throwError m!"#trjitt_reflect_def: expected a lambda in `{e}`"
        withLocalDeclD hName hTy fun h => do
          let ctxB := { ctx2 with depth := ctx2.depth + 1 }
          let o ← sealIfDeep ctxB (← erasedBinder tok2 ctxB fun tok c =>
            reflectTail retKind (hBody.instantiate1 h) (env.insert h.fvarId! .erased) liveGen tok c)
          return (← mkLambdaFVars #[h] o.r, ← mkLambdaFVars #[h] o.pf, o)
      let (aT, pfT, oT) ← branch args[3]! P
      let (aE, pfE, oE) ← branch args[4]! (mkNot P)
      let n := max oT.n oE.n
      let liftDep (pfL aL : Expr) (o : Out) (hTy : Expr) : ReflectM Expr := do
        if o.n == n then return pfL
        withLocalDeclD `h hTy fun h => do
          let oh ← lift { o with pf := mkApp pfL h, r := mkApp aL h } n
          mkLambdaFVars #[h] oh.pf
      let pfT ← liftDep pfT aT oT P
      let pfE ← liftDep pfE aE oE (mkNot P)
      let pf ← rule ``Bridge.sem_ifCond_dep #[natE n, ctx2.envE, ctx2.jpsE, jmpCondE m.jcc, aL.e, aR.e,
        oT.codeE, oE.codeE, aL.val, aR.val, P, inst, aT, aE, someReflE u64T aL.val,
        someReflE u64T aR.val, mkApp2 (mkConst lem) aL.val aR.val, pfT, pfE]
      let codeE := mkAppN (mkConst ``LcnfCode.ifCond) #[jmpCondE m.jcc, aL.e, aR.e, oT.codeE, oE.codeE]
      return { code := .ifCond m.jcc aL.arg aR.arg oT.code oE.code, codeE, n := n + 1,
               r := ← relatedOf pf, pf, env := ctx2.envE, jps := ctx2.jpsE }

/-- Reflect a tail-position term of the definition's return type. -/
private partial def reflectTail (retKind : RetKind) (e : Expr) (env : FVarMap)
    (liveGen curTok : Nat) (ctx : Ctx) : ReflectM Out := do
  let e ← unfoldMatcherIfNeeded e
  let alpha := (← get).alpha
  match e with
  | .letE name ty val body _ =>
    reflectLet name ty val body env liveGen curTok ctx (fun env' gen' tok' ctx' body' =>
      reflectTail retKind body' env' gen' tok' ctx')
  | .app (.lam name ty body _) val =>
    reflectLet name ty val body env liveGen curTok ctx (fun env' gen' tok' ctx' body' =>
      reflectTail retKind body' env' gen' tok' ctx')
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn.constName? with
    | some ``ite =>
      if args.size == 5 then
        let (o, _, _) ← reflectPropBranch args[1]! args[2]! env liveGen curTok ctx
          (fun tok c => reflectTail retKind args[3]! env liveGen tok c)
          (fun tok c => reflectTail retKind args[4]! env liveGen tok c)
        return o
      else throwError m!"#trjitt_reflect_def: unexpected `ite` arity in `{e}`"
    | some ``dite =>
      if args.size == 5 then
        match lamBodyIndep? args[3]!, lamBodyIndep? args[4]! with
        | some t, some f =>
          let (o, _, _) ← reflectPropBranch args[1]! args[2]! env liveGen curTok ctx
            (fun tok c => erasedBinder tok c fun tok' c' => reflectTail retKind t env liveGen tok' c')
            (fun tok c => erasedBinder tok c fun tok' c' => reflectTail retKind f env liveGen tok' c')
          return o
        | _, _ => reflectDepIte retKind e env liveGen curTok ctx
      else throwError m!"#trjitt_reflect_def: unexpected `dite` arity in `{e}`"
    | some ``cond =>
      if args.size == 4 then
        let (o, rt, re) ← reflectBoolBranch args[1]! env liveGen curTok ctx
          (fun tok c => reflectTail retKind args[2]! env liveGen tok c)
          (fun tok c => reflectTail retKind args[3]! env liveGen tok c)
        convert o (mkAppN (mkConst ``Bridge.ite_cond) #[alpha, args[1]!, decEqTrueE args[1]!, rt, re])
      else throwError m!"#trjitt_reflect_def: unexpected `cond` arity in `{e}`"
    | some ``Bool.casesOn =>
      if args.size == 4 then
        let (o, rt, re) ← reflectBoolBranch args[1]! env liveGen curTok ctx
          (fun tok c => reflectTail retKind args[3]! env liveGen tok c)
          (fun tok c => reflectTail retKind args[2]! env liveGen tok c)
        convert o (mkAppN (mkConst ``Bridge.ite_boolCasesOn) #[alpha, args[1]!, decEqTrueE args[1]!,
          rt, re])
      else throwError m!"#trjitt_reflect_def: unexpected `Bool.casesOn` arity in `{e}`"
    | some ``Option.casesOn =>
      -- `Option.casesOn α motive scrut noneArm someLam`
      if args.size == 5 then
        reflectMemOpBind retKind args[2]! (some args[3]!) args[4]! env liveGen curTok ctx
      else throwError m!"#trjitt_reflect_def: unexpected `Option.casesOn` arity in `{e}`"
    | some ``Bind.bind =>
      -- `Bind.bind m inst α β scrut someLam`
      if args.size == 6 then
        reflectMemOpBind retKind args[4]! none args[5]! env liveGen curTok ctx
      else throwError m!"#trjitt_reflect_def: unexpected `Bind.bind` arity in `{e}`"
    | some ``Option.bind =>
      -- `Option.bind α β scrut someLam`
      if args.size == 4 then
        reflectMemOpBind retKind args[2]! none args[3]! env liveGen curTok ctx
      else throwError m!"#trjitt_reflect_def: unexpected `Option.bind` arity in `{e}`"
    | _ =>
      match retKind with
      | .u64 =>
        reflectU64 e env liveGen curTok ctx leafRet
      | .optionU64 =>
        match fn.constName? with
        | some ``Option.some =>
          if args.size == 2 then
            reflectU64 args[1]! env liveGen curTok ctx leafRet
          else throwError m!"#trjitt_reflect_def: unexpected `Option.some` arity in `{e}`"
        | some ``Pure.pure =>
          if args.size == 4 then
            reflectU64 args[3]! env liveGen curTok ctx leafRet
          else throwError m!"#trjitt_reflect_def: unexpected `Pure.pure` arity in `{e}`"
        | some ``Option.none =>
          let st ← get
          leafAbort st.abortErrCode st.errE curTok ctx
        | _ =>
          throwError m!"#trjitt_reflect_def: unsupported `Option UInt64` tail expression `{e}`"
      | .optionState =>
        let pairOf? : Option Expr :=
          match fn.constName? with
          | some ``Option.some => if args.size == 2 then some args[1]! else none
          | some ``Pure.pure => if args.size == 4 then some args[3]! else none
          | _ => none
        if let some pairE := pairOf? then
          let pairE := pairE.consumeMData
          if pairE.getAppFn.isConstOf ``Prod.mk && pairE.getAppArgs.size == 4 then
            expectLiveMemTok env liveGen pairE.getAppArgs[3]!
            reflectU64 pairE.getAppArgs[2]! env liveGen curTok ctx leafRet
          else throwError m!"#trjitt_reflect_def: expected `some (val, mem)`, got `{e}`"
        else if fn.isConstOf ``Option.none then
          modify fun st => { st with hasExplicitNone := true }
          let st ← get
          leafAbort st.abortErrCode st.errE curTok ctx
        else
          throwError m!"#trjitt_reflect_def: unsupported `Option (UInt64 × GuestMem)` tail expression `{e}`"
      | .lcnfOutcome =>
        match fn.constName? with
        | some ``Trjitt.Lcnf.LcnfOutcome.ok =>
          if args.size == 2 then
            expectLiveMemTok env liveGen args[1]!
            reflectU64 args[0]! env liveGen curTok ctx leafRet
          else throwError m!"#trjitt_reflect_def: unexpected `LcnfOutcome.ok` arity in `{e}`"
        | some ``Trjitt.Lcnf.LcnfOutcome.abort =>
          if args.size == 2 then
            let some errCode := extractU64Lit? args[0]!
              | throwError m!"#trjitt_reflect_def: `LcnfOutcome.abort` error code must be a `UInt64` literal, got `{args[0]!}`"
            expectLiveMemTok env liveGen args[1]!
            leafAbort errCode args[0]! curTok ctx
          else throwError m!"#trjitt_reflect_def: unexpected `LcnfOutcome.abort` arity in `{e}`"
        | some ``Trjitt.Lcnf.LcnfOutcome.trap =>
          if args.size == 1 then
            if args[0]!.consumeMData.isConstOf ``Trjitt.Sbpf.ExitCode.divByZeroOrOverflow then
              leafDivTrap curTok ctx
            else
              throwError m!"#trjitt_reflect_def: explicit `LcnfOutcome.trap` only supports `.divByZeroOrOverflow` in tail position (memory `.trap .accessViolation` must arise from `GuestMem.load`/`store`), got `{e}`"
          else throwError m!"#trjitt_reflect_def: unexpected `LcnfOutcome.trap` arity in `{e}`"
        | _ =>
          throwError m!"#trjitt_reflect_def: unsupported `LcnfOutcome` tail expression `{e}`"
end

/-! ### 5. The command -/

private structure ReflectedParamInfo where
  userName : Name
  qty      : LcnfQty
  lcnfId   : Nat
  typeExpr : Expr

/-- The reflected function and the proof of its `_sem` theorem. -/
private structure ReflectResult where
  lcnfFun         : LcnfFun
  /-- `fun ps => LcnfFun.mk name params body`'s body: the definition's value. -/
  funE            : Expr
  retKind         : RetKind
  origParams      : List ReflectedParamInfo
  hasExplicitNone : Bool
  abortErrCode    : UInt64
  minFuel         : Nat
  /-- The closed proof of the `_sem` statement. -/
  semProof        : Expr

private def collectParams (fnName : Name) (xs : Array Expr) :
    ReflectM (Array LcnfParam × List ReflectedParamInfo × FVarMap × Option (Nat × Expr)) := do
  let mut lcnfParams : Array LcnfParam := #[]
  let mut origParams : Array ReflectedParamInfo := #[]
  let mut fvarMap : FVarMap := {}
  let mut memTokOpt : Option (Nat × Expr) := none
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
      fvarMap := fvarMap.insert x.fvarId! (.scalar (varArg pid x))
    else if ← isGuestMemType decl.type then
      if memTokOpt.isSome then
        throwError m!"#trjitt_reflect_def: `{fnName}` has multiple `GuestMem` parameters; expected at most one linear token"
      lcnfParams := lcnfParams.push (LcnfParam.mk pid .one)
      origParams := origParams.push (ReflectedParamInfo.mk decl.userName .one pid decl.type)
      fvarMap := fvarMap.insert x.fvarId! (.memVar 0)
      memTokOpt := some (pid, x)
    else
      throwError m!"#trjitt_reflect_def: unsupported parameter `{decl.userName} : {decl.type}` in `{fnName}` (expected `UInt64`, `GuestMem`, or `Prop`)"
  return (lcnfParams, origParams.toList, fvarMap, memTokOpt)

private def reflectDefinition (fnName target : Name) (targetStr : String) : MetaM ReflectResult := do
  let env ← getEnv
  let some cinfo := env.find? fnName
    | throwError m!"#trjitt_reflect_def: declaration `{fnName}` not found in environment"
  let .defnInfo dval := cinfo
    | throwError m!"#trjitt_reflect_def: `{fnName}` is not a `def` (`ConstantInfo.defnInfo`)"
  if !dval.levelParams.isEmpty then
    throwError m!"#trjitt_reflect_def: universe-polymorphic definitions are not supported (`{fnName}`)"
  lambdaTelescope dval.value fun xs body => do
    let alpha ← inferType body
    let retKind ← classifyRetType alpha
    let errCode : UInt64 := 1
    let errE ← mkNumeral u64T errCode.toNat
    let ((lcnfParams, origParams, fvarMap, memTokOpt), st1) ←
      (collectParams fnName xs).run { retKind, alpha, errE, abortErrCode := errCode, auxBase := target }
    -- the memory: the definition's `GuestMem` parameter, or a new argument
    let withMem {β} (k : Nat → Expr → Array LcnfParam → Array Expr → ReflectState → MetaM β) : MetaM β :=
      match memTokOpt with
      | some (tid, m) => k tid m lcnfParams #[] st1
      | none =>
        withLocalDeclD `mem memT fun m =>
          let tid := st1.nextVar
          k tid m (lcnfParams.push ⟨tid, .one⟩) #[m] { st1 with nextVar := tid + 1 }
    withMem fun tid memE params extraMem st2 => do
      let st2 := { st2 with memE }
      let pairT := mkApp2 (mkConst ``Prod [0, 0]) u64T memT
      -- the relation and, for `Option (UInt64 × GuestMem)`, its leaf facts as locals
      let relT ← mkArrow outT (← mkArrow alpha (mkSort 0))
      let relLocal := retKind == .optionState
      -- only an `Option (UInt64 × GuestMem)` result has its relation as a local
      let withRelLocals {β} (k : Expr → Expr → Expr → Expr → MetaM β) : MetaM β := do
        if !relLocal then return ← k default default default default
        withLocalDeclD `rel relT fun relF => do
          let hTrapT := mkApp2 relF trapAvE (noneE pairT)
          let hRetT ← withLocalDeclD `v u64T fun v => withLocalDeclD `m memT fun m => do
            mkForallFVars #[v, m] (mkApp2 relF (okE v m) (someE pairT (mkApp4 (mkConst ``Prod.mk [0, 0]) u64T memT v m)))
          let hNoneT ← withLocalDeclD `m memT fun m => do
            mkForallFVars #[m] (mkApp2 relF (abortE errE m) (noneE pairT))
          withLocalDeclD `hTrap hTrapT fun hTrap => withLocalDeclD `hRet hRetT fun hRet =>
            withLocalDeclD `hNone hNoneT fun hNone => k relF hTrap hRet hNone
      withRelLocals fun relF hTrap hRet hNone => do
      let rel : Expr ← match retKind with
        | .u64 => pure (.lam `o outT (.lam `x alpha
            (mkApp3 (mkConst ``Eq [1]) outT (.bvar 1) (okE (.bvar 0) memE)) .default) .default)
        | .optionU64 => pure (.lam `o outT (.lam `x alpha
            (mkApp3 (mkConst ``Eq [1]) outT (.bvar 1)
              (mkApp3 (mkConst ``optionU64ToLcnfOutcome) errE memE (.bvar 0))) .default) .default)
        | .lcnfOutcome => pure (mkApp (mkConst ``Eq [1]) outT)
        | .optionState => pure relF
      let st3 := { st2 with rel, hTrap, hRet, hNone }
      -- the initial environment, in the order `initFunEnvAux` binds the parameters
      let valOf (p : LcnfParam) : Expr :=
        match p.qty with
        | .zero => erasedV
        | .one => memV memE
        | .many => u64V ((xs.toList.zip origParams).findSome? fun (x, oi) =>
            if oi.lcnfId == p.id then some x else none).get!
      let env0 := params.foldl (fun acc p => setE acc p.id (valOf p)) (mkConst ``LcnfEnv.empty)
      let ctx0 : Ctx := { envE := env0, jpsE := mkApp (mkConst ``List.nil [0]) (mkConst ``LcnfJpEntry),
                          toks := ({} : Std.HashMap Nat Expr).insert tid memE }
      let (o, st4) ← (reflectTail retKind body fvarMap 0 tid ctx0).run st3
      let lcnfFun : LcnfFun := { name := targetStr, params := params.toList, body := o.code }
      let minFuel := codeFuelBound o.code + 4
      if o.n > minFuel then
        throwError "#trjitt_reflect_def: internal: proof needs fuel {o.n} above the bound {minFuel}"
      let funE := mkApp3 (mkConst ``LcnfFun.mk) (mkStrLit targetStr) (paramsE params.toList) o.codeE
      let manyArgs := (xs.toList.zip origParams).filterMap fun (x, oi) =>
        if oi.qty == .many then some x else none
      let argsE := listE u64T manyArgs
      let hasNone := st4.hasExplicitNone
      let semProof ← do
        let minE := mkNatLit minFuel
        withLocalDeclD `fuel (mkConst ``Nat) fun fuel => do
        withLocalDeclD `hFuel (← mkAppM ``LE.le #[minE, fuel]) fun hFuel => do
          let hn := mkAppN (mkConst ``Nat.le_trans) #[natE o.n, minE, fuel,
            mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (natE o.n) minE (reflE boolT (mkConst ``Bool.true)),
            hFuel]
          let hinit := someReflE (mkConst ``LcnfEnv) env0
          let core := mkAppN (mkConst ``Bridge.sem_fun) #[alpha, rel, mkConst target, argsE, memE, env0,
            natE o.n, fuel, o.r, hinit, o.pf, hn]
          let core ← if relLocal then
              let errC := errE
              if hasNone then
                let relE := mkApp (mkConst ``LcnfMatchesOptionState) errC
                let trapPf := mkConst ``True.intro
                let retPf ← withLocalDeclD `v u64T fun v => withLocalDeclD `m memT fun m =>
                  mkLambdaFVars #[v, m] (mkApp4 (mkConst ``And.intro) (mkApp3 (mkConst ``Eq [1]) u64T v v)
                    (mkApp3 (mkConst ``Eq [1]) memT m m) (reflE u64T v) (reflE memT m))
                let nonePf ← withLocalDeclD `m memT fun m => mkLambdaFVars #[m] (reflE u64T errC)
                pure (mkAppN (← mkLambdaFVars #[relF, hTrap, hRet, hNone] core) #[relE, trapPf, retPf, nonePf])
              else
                let relE := .lam `o outT (.lam `x alpha
                  (mkApp3 (mkConst ``Eq [1]) outT (.bvar 1) (mkApp (mkConst ``memOptionToLcnfOutcome) (.bvar 0)))
                  .default) .default
                let trapPf := reflE outT trapAvE
                let retPf ← withLocalDeclD `v u64T fun v => withLocalDeclD `m memT fun m =>
                  mkLambdaFVars #[v, m] (reflE outT (okE v m))
                if core.containsFVar hNone.fvarId! then
                  throwError "#trjitt_reflect_def: internal: abort leaf without an explicit `none`"
                pure (mkAppN (← mkLambdaFVars #[relF, hTrap, hRet] core) #[relE, trapPf, retPf])
            else pure core
          mkLambdaFVars (xs ++ extraMem ++ #[fuel, hFuel]) core
      return {
        lcnfFun, funE, retKind, origParams, hasExplicitNone := hasNone,
        abortErrCode := errCode, minFuel, semProof
      }

private def natToTerm (n : Nat) : Term :=
  Syntax.mkNumLit (toString n)

private def u64ToTerm (v : UInt64) : CommandElabM Term := do
  `((($(natToTerm v.toNat) : UInt64)))

private def listToTerm (ts : List Term) : CommandElabM Term := do
  `([$ts.toArray,*])

private def buildPiType (params : List (Ident × Term)) (body : Term) : CommandElabM Term := do
  params.foldrM (fun (id, ty) acc => `(∀ ($id : $ty), $acc)) body

/-- Elaborate a closed statement. -/
private def elabStatement (stx : Term) : CommandElabM Expr :=
  liftTermElabM do
    let ty ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ty

/-- `#trjitt_reflect_def f as fLcnf`: emit `def fLcnf : LcnfFun` from the definition `f`, and
    the theorems `fLcnf_qtt_linear`, `fLcnf_sem`, `fLcnf_eq_lean_def`, `fLcnf_ne_outOfFuel`
    and `fLcnf_erased_and_imp_eq_lean_def` (see the module documentation). -/
elab "#trjitt_reflect_def " fnIdent:ident " as " targetIdent:ident : command => do
  let fnName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo fnIdent
  let targetShortName := targetIdent.getId
  let targetName := (← getCurrNamespace) ++ targetShortName
  let res ← liftTermElabM <| reflectDefinition fnName targetName targetShortName.toString
  -- 1. `def <target> : LcnfFun`
  liftCoreM do
    let env ← getEnv
    addAndCompile <| .defnDecl {
      name := targetName, levelParams := [], type := mkConst ``LcnfFun, value := res.funE,
      hints := .regular (getMaxHeight env res.funE + 1), safety := .safe }
  -- 2. `<target>_qtt_linear`, by evaluating the checker in the kernel (the elaborator's own
  --    evaluation of it recurses as deep as the program is long)
  let qttId := mkIdent (targetShortName.appendAfter "_qtt_linear")
  elabCommand (← `(command|
    theorem $qttId : Trjitt.Lcnf.checkQttLinearFun $targetIdent = true := by decide +kernel))
  -- 3. the binders of the statements: the definition's parameters, `mem` when it has no
  --    `GuestMem` parameter, then `fuel` and `hFuel`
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
  let evalTerm ← `(Trjitt.Lcnf.evalLcnfFun $fuelId $targetIdent $manyListTerm $memId)
  let evalErasedTerm ←
    `(Trjitt.Lcnf.evalLcnfFun $fuelId (Trjitt.Lcnf.eraseZeroQtyFun $targetIdent) $manyListTerm $memId)
  let evalImpTerm ← `(Trjitt.Lcnf.evalLcnfImpFun $fuelId $targetIdent $manyListTerm $memId)
  -- how an outcome stands for the definition's result
  let errTerm ← u64ToTerm res.abortErrCode
  let relTo (o : Term) : CommandElabM Term :=
    match res.retKind with
    | .u64 => `($o = Trjitt.Lcnf.LcnfOutcome.ok $fnCallTerm $memId)
    | .optionU64 => `($o = Trjitt.Lcnf.ReflectDef.optionU64ToLcnfOutcome $errTerm $memId $fnCallTerm)
    | .optionState =>
      if res.hasExplicitNone then
        `(Trjitt.Lcnf.ReflectDef.LcnfMatchesOptionState $errTerm $o $fnCallTerm)
      else `($o = Trjitt.Lcnf.ReflectDef.memOptionToLcnfOutcome $fnCallTerm)
    | .lcnfOutcome => `($o = $fnCallTerm)
  -- 4. `<target>_sem`, proved by the term the reflector built
  let semName := targetName.appendAfter "_sem"
  let semId := mkIdent (targetShortName.appendAfter "_sem")
  let semType ← elabStatement (← buildPiType piParamsList
    (← `($evalTerm ≠ Trjitt.Lcnf.LcnfOutcome.outOfFuel ∧ $(← relTo evalTerm))))
  liftCoreM <| addDecl <| .thmDecl {
    name := semName, levelParams := [], type := semType, value := res.semProof }
  let semCall : Term := Syntax.mkApp semId allCallTerms
  -- 5. `<target>_eq_lean_def` and `<target>_ne_outOfFuel`
  let eqId := mkIdent (targetShortName.appendAfter "_eq_lean_def")
  let eqType ← buildPiType piParamsList (← relTo evalTerm)
  elabCommand (← `(command|
    theorem $eqId : $eqType := fun $allIntroIds* => ($semCall).2))
  let neId := mkIdent (targetShortName.appendAfter "_ne_outOfFuel")
  let neType ← buildPiType piParamsList (← `($evalTerm ≠ Trjitt.Lcnf.LcnfOutcome.outOfFuel))
  elabCommand (← `(command|
    theorem $neId : $neType := fun $allIntroIds* => ($semCall).1))
  -- 6. `<target>_erased_and_imp_eq_lean_def`
  let eqCallTerm : Term := Syntax.mkApp eqId allCallTerms
  let neCallTerm : Term := Syntax.mkApp neId allCallTerms
  let impId := mkIdent (targetShortName.appendAfter "_erased_and_imp_eq_lean_def")
  let impType ← buildPiType piParamsList (← `($(← relTo evalErasedTerm) ∧ $(← relTo evalImpTerm)))
  if res.retKind == .optionState && res.hasExplicitNone then
    elabCommand (← `(command|
      theorem $impId : $impType := by
        intro $allIntroIds*
        have hbase := $eqCallTerm
        have hne := $neCallTerm
        constructor
        · rw [Trjitt.Lcnf.lcnf_zero_erasure_fun_sound $targetIdent $qttId $fuelId $manyListTerm $memId
            (fun _ => some .erased) _ rfl hne]
          exact hbase
        · rw [← Trjitt.Lcnf.checkLinearToken_fun_sound_default $targetIdent $qttId $fuelId $manyListTerm $memId]
          exact hbase))
  else
    elabCommand (← `(command|
      theorem $impId : $impType := by
        intro $allIntroIds*
        have hbase := $eqCallTerm
        have hne := $neCallTerm
        constructor
        · exact Trjitt.Lcnf.lcnf_zero_erasure_fun_sound $targetIdent $qttId $fuelId $manyListTerm $memId
            (fun _ => some .erased) _ hbase (fun h => hne (hbase.trans h))
        · rw [← Trjitt.Lcnf.checkLinearToken_fun_sound_default $targetIdent $qttId $fuelId $manyListTerm $memId]
          exact hbase))
  let zeroCount := (res.lcnfFun.params.filter (fun p => p.qty == .zero)).length
  let manyCount := (res.lcnfFun.params.filter (fun p => p.qty == .many)).length
  logInfo m!"[ReflectDef] `{fnName}` → `{targetShortName}` ({manyCount} scalar, {zeroCount} erased, 1 memory parameter; minFuel = {res.minFuel}): `{targetShortName}_qtt_linear`, `{targetShortName}_sem`, `{targetShortName}_eq_lean_def`, `{targetShortName}_ne_outOfFuel`, `{targetShortName}_erased_and_imp_eq_lean_def`"

/-! ### 6. Examples -/

/-- An `Option UInt64` result with an erased `Prop` parameter. -/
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

/-- `UInt64` arithmetic, bitwise operations and shifts, a `let` bound to an `if` (a join
    point), `cond`, and an erased `Prop` parameter and `let`. -/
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

/-- A load and a store in `Option` `do` notation. -/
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

/-- Loads, stores, guards and aborts by `match` with an `LcnfOutcome` result. -/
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

/-- An `Option (UInt64 × GuestMem)` result that is also `none` by its own guard; its theorem
    is the relation `LcnfMatchesOptionState`. -/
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

/-- An explicit `.trap .divByZeroOrOverflow` result. -/
def checkedNonZeroDivTrap (x : UInt64) (mem : GuestMem) : LcnfOutcome :=
  if x == 0 then .trap .divByZeroOrOverflow
  else .ok (x + 1) mem

#trjitt_reflect_def checkedNonZeroDivTrap as checkedNonZeroDivTrapLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedNonZeroDivTrapLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedNonZeroDivTrapLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.checkedNonZeroDivTrapLcnf_erased_and_imp_eq_lean_def

/-- The `set` test `(x &&& mask) != 0` kept as a `0`/`1` value and negated. -/
def bitmaskFlagContract (x mask : UInt64) : UInt64 :=
  let hit := (x &&& mask) != 0
  cond (!hit) (x + 1) (x + 2)

#trjitt_reflect_def bitmaskFlagContract as bitmaskFlagContractLcnf

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitmaskFlagContractLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitmaskFlagContractLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.bitmaskFlagContractLcnf_erased_and_imp_eq_lean_def

/-- Loads and stores at nonzero signed 16-bit displacements (`addr + 8`, `addr - 8`). -/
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
/-- The displacements of the loads and stores in an `LcnfCode`, in order. -/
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

/-- The displacements in `offsetVaultTransferLcnf`, in order. -/
theorem offsetVaultTransferLcnf_uses_nonzero_int16_offsets :
    (collectMemOffsetsAux #[] offsetVaultTransferLcnf.body).toList = [-8, 8, -8, 8] := by
  decide

#trjitt_verify_axioms Trjitt.Lcnf.ReflectDef.offsetVaultTransferLcnf_uses_nonzero_int16_offsets

/-! ### 7. Evaluations on concrete inputs -/

/-- The reflected functions evaluated on concrete inputs agree with the definitions. -/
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
