/-
  Trjitt.Lcnf.Syntax
  Quantitative SolanaM LCNF (Lean Compiler Normal Form) Core Syntax.

  Pure, total (`0 MetaM`, `0 partial`) AST for quantitative LCNF targeting Solana sBPF:
  - `LcnfQty`: `.zero` (erased Prop/type/ghost), `.one` (single-threaded linear `GuestMem`
    world state token), `.many` (unrestricted 64-bit `UInt64` computational scalar).
  - `LcnfPrimOp`: complete 64-bit & 32-bit Solana arithmetic, bitwise, shift, checked
    division/remainder, and signed/unsigned comparison primitives.
  - `LcnfCode`: ANF let-bindings (including `.erasedProof` for `.zero` binders), linear
    guest-memory `letMemLoad`/`letMemStore`, `assertGuard`, lexical `jpDecl`/`jmp` join
    points with mixed `.zero`/`.one`/`.many` parameters, bounded tail-join `jpLoop` loops,
    64-bit `ifCond` branches, algebraic `casesTag` dispatch, `abortWith`, and `ret`.
-/

import Trjitt.Sbpf

namespace Trjitt.Lcnf

open Trjitt.Sbpf

/-! ### 1. Quantitative Usage Grades, Parameters & Atomic Arguments -/

/-- Quantitative Type Theory (QTT) usage grade for LCNF binders:
    - `.zero`: compile-time erased `Prop` proof, type, or ghost witness (0 insns, 0 regs)
    - `.one`: single-threaded linear `GuestMem` / world state token (0 regs, in-place mutation)
    - `.many`: unrestricted 64-bit `UInt64` computational scalar (1 sBPF register) -/
inductive LcnfQty where
  | zero
  | one
  | many
  deriving Repr, DecidableEq, Inhabited

/-- Typed LCNF binder parameter with explicit variable identifier and QTT quantity. -/
structure LcnfParam where
  id  : Nat
  qty : LcnfQty
  deriving Repr, DecidableEq, Inhabited

/-- Atomic LCNF argument (ANF operand). -/
inductive LcnfArg where
  | var    (id : Nat)
  | litU64 (v : UInt64)
  | erased
  deriving Repr, DecidableEq, Inhabited

/-! ### 2. Primitive 64-bit / 32-bit Solana ALU & Comparison Operations -/

/-- Pure and trapping primitive operations over 64-bit / 32-bit `UInt64` registers:
    - `add64`, `sub64`, `mul64`, `udiv64Checked`, `umod64Checked`, `sdiv64Checked`,
      `smod64Checked`, `and64`, `or64`, `xor64`, `shl64`, `shr64`, `arsh64`
    - `add32`, `sub32`, `mul32`, `udiv32Checked`, `umod32Checked`, `and32`, `or32`,
      `xor32`, `shl32`, `shr32`, `arsh32`
    - Boolean comparisons yielding `1 : UInt64` (true) or `0 : UInt64` (false):
      `cmpEq`, `cmpNe`, `cmpLt` (signed), `cmpLe` (signed), `cmpGt` (signed), `cmpGe` (signed),
      `cmpUlt` (unsigned), `cmpUle` (unsigned), `cmpUgt` (unsigned), `cmpUge` (unsigned). -/
inductive LcnfPrimOp where
  -- 64-bit arithmetic & bitwise
  | add64
  | sub64
  | mul64
  | udiv64Checked
  | umod64Checked
  | sdiv64Checked
  | smod64Checked
  | and64
  | or64
  | xor64
  | shl64
  | shr64
  | arsh64
  -- 32-bit arithmetic & bitwise
  | add32
  | sub32
  | mul32
  | udiv32Checked
  | umod32Checked
  | and32
  | or32
  | xor32
  | shl32
  | shr32
  | arsh32
  -- 64-bit comparisons (yield 1 or 0)
  | cmpEq
  | cmpNe
  | cmpLt    -- signed `<` (`JmpCond.slt`)
  | cmpLe    -- signed `≤` (`JmpCond.sle`)
  | cmpGt    -- signed `>` (`JmpCond.sgt`)
  | cmpGe    -- signed `≥` (`JmpCond.sge`)
  | cmpUlt   -- unsigned `<` (`JmpCond.lt`)
  | cmpUle   -- unsigned `≤` (`JmpCond.le`)
  | cmpUgt   -- unsigned `>` (`JmpCond.gt`)
  | cmpUge   -- unsigned `≥` (`JmpCond.ge`)
  deriving Repr, DecidableEq, Inhabited

/-- Right-hand side of a non-memory ANF `letVal` binding. -/
inductive LcnfLetRhs where
  | arg         (a : LcnfArg)
  | primOp      (op : LcnfPrimOp) (lhs rhs : LcnfArg)
  | endian      (kind : EndianKind) (a : LcnfArg)
  | erasedProof
  deriving Repr, DecidableEq, Inhabited

/-! ### 3. Quantitative `SolanaM` LCNF Code Blocks & Top-Level Functions -/

/-- ANF-flattened quantitative `SolanaM` LCNF code block. -/
inductive LcnfCode where
  /-- Pure or checked-ALU let binding (`.zero` binders use `.erasedProof` / erased args and emit 0 insns). -/
  | letVal      (param : LcnfParam) (rhs : LcnfLetRhs) (body : LcnfCode)
  /-- Linear guest-memory load at `addr + sext(off)`: consumes `.one` `tokIn`, binds `valParam : .many`
      and fresh `.one` `tokOut` (or traps with `.accessViolation`). -/
  | letMemLoad  (valParam : LcnfParam) (tokOut : LcnfParam)
                (w : MemWidth) (addr : LcnfArg) (off : Int16) (tokIn : LcnfArg)
                (body : LcnfCode)
  /-- Linear guest-memory store at `addr + sext(off)`: consumes `.one` `tokIn`, binds fresh `.one`
      `tokOut` holding updated `GuestMem` (or traps with `.accessViolation`). -/
  | letMemStore (tokOut : LcnfParam)
                (w : MemWidth) (addr : LcnfArg) (off : Int16) (val : LcnfArg) (tokIn : LcnfArg)
                (body : LcnfCode)
  /-- `SvmStep` guard assertion: if `cond lhs rhs` is false, aborts with `errCode` in `r0`
      and current `GuestMem`; otherwise continues `body`. -/
  | assertGuard (cond : JmpCond) (lhs rhs : LcnfArg) (errCode : UInt64)
                (tok : LcnfArg) (body : LcnfCode)
  /-- Lexical non-recursive join-point declaration (`params` may mix `.zero`, `.one`, and `.many`). -/
  | jpDecl      (jpId : Nat) (params : List LcnfParam) (jpBody : LcnfCode) (body : LcnfCode)
  /-- Lexical tail-join loop: binds `params` to `initArgs` and enters `loopBody`, where
      `.jmp jpId nextArgs` jumps back to the loop header with parallel register reassignment. -/
  | jpLoop      (jpId : Nat) (params : List LcnfParam) (initArgs : List LcnfArg) (loopBody : LcnfCode)
  /-- Tail jump to an enclosing `jpDecl` or `jpLoop`. -/
  | jmp         (jpId : Nat) (args : List LcnfArg)
  /-- 64-bit conditional branch. -/
  | ifCond      (cond : JmpCond) (lhs rhs : LcnfArg) (thenBranch elseBranch : LcnfCode)
  /-- Algebraic constructor/tag dispatch (e.g. `(ok, err)` `SvmStep` or `Fin k` discriminators). -/
  | casesTag    (scrut : LcnfArg) (arms : List (UInt64 × LcnfCode)) (defaultArm : LcnfCode)
  /-- Early `SvmStep` error-code return in `r0` preserving `GuestMem`. -/
  | abortWith   (errCode : UInt64) (tok : LcnfArg)
  /-- Clean return placing `retVal` in `r0` with final `GuestMem`. -/
  | ret         (retVal : LcnfArg) (tok : LcnfArg)
  deriving Repr, Inhabited

/-- Top-level quantitative `SolanaM` LCNF function. -/
structure LcnfFun where
  name   : String
  params : List LcnfParam
  body   : LcnfCode
  deriving Repr, Inhabited

/-! ### 4. Pure Syntactic Utilities (Parameter Filtering & Variable Collection) -/

/-- Keep only parameters whose quantity is `.many`. -/
def manyParams (ps : List LcnfParam) : List LcnfParam :=
  ps.filter (fun p => p.qty == .many)

/-- Keep only parameters whose quantity is not `.zero`. -/
def nonZeroParams (ps : List LcnfParam) : List LcnfParam :=
  ps.filter (fun p => p.qty != .zero)

/-- Extract the parameter IDs of `.many` parameters. -/
def manyParamIds (ps : List LcnfParam) : List Nat :=
  (manyParams ps).map (·.id)

/-- Find the unique `.one`-quantity linear state token parameter ID in `ps`, if exactly one exists. -/
def uniqueOneParamId? (ps : List LcnfParam) : Option Nat :=
  match ps.filter (fun p => p.qty == .one) with
  | [p] => some p.id
  | _   => none

/-- Drop arguments corresponding to `.zero`-quantity parameters. -/
def dropZeroQtyArgs : List LcnfQty → List LcnfArg → List LcnfArg
  | [], args => args
  | q :: qs, a :: as =>
    if q == .zero then dropZeroQtyArgs qs as
    else a :: dropZeroQtyArgs qs as
  | _ :: _, [] => []

/-- Replace arguments corresponding to `.zero`-quantity parameters with `.erased`. -/
def eraseZeroQtyArgs : List LcnfParam → List LcnfArg → List LcnfArg
  | [], args => args
  | p :: ps, a :: as =>
    (if p.qty == .zero then .erased else a) :: eraseZeroQtyArgs ps as
  | _ :: _, [] => []

/-- Keep only arguments corresponding to `.many`-quantity parameters. -/
def selectManyArgs : List LcnfParam → List LcnfArg → List LcnfArg
  | [], _ => []
  | p :: ps, a :: as =>
    if p.qty == .many then a :: selectManyArgs ps as
    else selectManyArgs ps as
  | _ :: _, [] => []

/-- Find the argument corresponding to the first `.one`-quantity parameter. -/
def selectOneArg? : List LcnfParam → List LcnfArg → Option LcnfArg
  | [], _ => none
  | p :: ps, a :: as =>
    if p.qty == .one then some a else selectOneArg? ps as
  | _ :: _, [] => none

/-- Check that a list of `Nat`s has no duplicate entries (pure decidable `Bool`). -/
def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNat xs

/-- Variable ID referenced by an `LcnfArg`, if any. -/
def argVars : LcnfArg → List Nat
  | .var id => [id]
  | _       => []

/-- Variable IDs referenced by an `LcnfLetRhs`. -/
def rhsVars : LcnfLetRhs → List Nat
  | .arg a          => argVars a
  | .primOp _ l r   => argVars l ++ argVars r
  | .endian _ a     => argVars a
  | .erasedProof    => []

/-- Variable IDs referenced by a list of `LcnfArg`s. -/
def argsVars : List LcnfArg → List Nat
  | []      => []
  | a :: as => argVars a ++ argsVars as

/-- Remove a list of bound IDs from a variable list. -/
def removeVars (bound : List Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun id => !(bound.contains id))

mutual
/-- Collect all free variable IDs appearing in `c` (conservatively including any bound-free
    occurrences across branches, arms, and join points). Structurally recursive. -/
def freeVars : LcnfCode → List Nat
  | .letVal p rhs body =>
    rhsVars rhs ++ removeVars [p.id] (freeVars body)
  | .letMemLoad vp tp _ addr _ tokIn body =>
    argVars addr ++ argVars tokIn ++ removeVars [vp.id, tp.id] (freeVars body)
  | .letMemStore tp _ addr _ val tokIn body =>
    argVars addr ++ argVars val ++ argVars tokIn ++ removeVars [tp.id] (freeVars body)
  | .assertGuard _ l r _ tok body =>
    argVars l ++ argVars r ++ argVars tok ++ freeVars body
  | .jpDecl _ params jpBody body =>
    removeVars (params.map (·.id)) (freeVars jpBody) ++ freeVars body
  | .jpLoop _ params initArgs loopBody =>
    argsVars initArgs ++ removeVars (params.map (·.id)) (freeVars loopBody)
  | .jmp _ args =>
    argsVars args
  | .ifCond _ l r t f =>
    argVars l ++ argVars r ++ freeVars t ++ freeVars f
  | .casesTag scrut arms defArm =>
    argVars scrut ++ freeVarsArms arms ++ freeVars defArm
  | .abortWith _ tok =>
    argVars tok
  | .ret rv tok =>
    argVars rv ++ argVars tok
termination_by structural c => c

def freeVarsArms : List (UInt64 × LcnfCode) → List Nat
  | [] => []
  | (_, arm) :: rest => freeVars arm ++ freeVarsArms rest
termination_by structural arms => arms
end

mutual
/-- Pure syntactic QTT `.zero`-erasure pass on `LcnfCode`:
    - Removes every `.letVal p _ body` with `p.qty == .zero`,
    - Drops all `.zero` parameters from `jpDecl` and `jpLoop`, and
    - Drops the corresponding arguments from `jmp` and `jpLoop.initArgs`. -/
def eraseZeroQtyCode (jpQtys : List (Nat × List LcnfQty)) : LcnfCode → LcnfCode
  | .letVal p rhs body =>
    if p.qty == .zero then
      eraseZeroQtyCode jpQtys body
    else
      .letVal p rhs (eraseZeroQtyCode jpQtys body)
  | .letMemLoad vp tp w addr off tokIn body =>
    .letMemLoad vp tp w addr off tokIn (eraseZeroQtyCode jpQtys body)
  | .letMemStore tp w addr off val tokIn body =>
    .letMemStore tp w addr off val tokIn (eraseZeroQtyCode jpQtys body)
  | .assertGuard cond l r errCode tok body =>
    .assertGuard cond l r errCode tok (eraseZeroQtyCode jpQtys body)
  | .jpDecl jpId params jpBody body =>
    let qtys := params.map (·.qty)
    .jpDecl jpId (nonZeroParams params)
      (eraseZeroQtyCode jpQtys jpBody)
      (eraseZeroQtyCode ((jpId, qtys) :: jpQtys) body)
  | .jpLoop jpId params initArgs loopBody =>
    let qtys := params.map (·.qty)
    .jpLoop jpId (nonZeroParams params) (dropZeroQtyArgs qtys initArgs)
      (eraseZeroQtyCode ((jpId, qtys) :: jpQtys) loopBody)
  | .jmp jpId args =>
    match jpQtys.find? (fun p => p.1 == jpId) with
    | some (_, qtys) => .jmp jpId (dropZeroQtyArgs qtys args)
    | none           => .jmp jpId args
  | .ifCond cond l r t f =>
    .ifCond cond l r (eraseZeroQtyCode jpQtys t) (eraseZeroQtyCode jpQtys f)
  | .casesTag scrut arms defArm =>
    .casesTag scrut (eraseZeroQtyArms jpQtys arms) (eraseZeroQtyCode jpQtys defArm)
  | .abortWith errCode tok =>
    .abortWith errCode tok
  | .ret rv tok =>
    .ret rv tok
termination_by structural c => c

def eraseZeroQtyArms (jpQtys : List (Nat × List LcnfQty)) :
    List (UInt64 × LcnfCode) → List (UInt64 × LcnfCode)
  | [] => []
  | (tag, arm) :: rest => (tag, eraseZeroQtyCode jpQtys arm) :: eraseZeroQtyArms jpQtys rest
termination_by structural arms => arms
end

/-- Top-level QTT `.zero`-erasure pass on `LcnfFun`. -/
def eraseZeroQtyFun (f : LcnfFun) : LcnfFun where
  name   := f.name
  params := nonZeroParams f.params
  body   := eraseZeroQtyCode [] f.body

/-! ### 5. Basic Algebraic Lemmas on Parameter & Argument Filters -/

theorem manyParams_nonZeroParams (ps : List LcnfParam) :
    manyParams (nonZeroParams ps) = manyParams ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold manyParams nonZeroParams at ih ⊢
    cases hq : p.qty <;> simp [List.filter_cons, hq, ih]

theorem uniqueOneParamId_nonZeroParams (ps : List LcnfParam) :
    uniqueOneParamId? (nonZeroParams ps) = uniqueOneParamId? ps := by
  unfold uniqueOneParamId? nonZeroParams
  have hfilt : (ps.filter (fun p => p.qty != .zero)).filter (fun p => p.qty == .one) =
      ps.filter (fun p => p.qty == .one) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases hq : p.qty <;> simp [List.filter_cons, hq, ih]
  rw [hfilt]

@[simp] theorem selectManyArgs_nil (ps : List LcnfParam) : selectManyArgs ps [] = [] := by
  cases ps <;> rfl

@[simp] theorem selectOneArg_nil (ps : List LcnfParam) : selectOneArg? ps [] = none := by
  cases ps <;> rfl

theorem selectManyArgs_dropZeroQtyArgs (ps : List LcnfParam) (args : List LcnfArg) :
    selectManyArgs (nonZeroParams ps) (dropZeroQtyArgs (ps.map (·.qty)) args) =
      selectManyArgs ps args := by
  induction ps generalizing args with
  | nil => rfl
  | cons p ps ih =>
    unfold nonZeroParams at ih ⊢
    cases args with
    | nil =>
      cases hq : p.qty <;> simp [List.filter_cons, dropZeroQtyArgs, selectManyArgs, hq]
    | cons a as =>
      cases hq : p.qty <;>
        simp [List.filter_cons, dropZeroQtyArgs, selectManyArgs, hq, ih]

theorem selectOneArg_dropZeroQtyArgs (ps : List LcnfParam) (args : List LcnfArg) :
    selectOneArg? (nonZeroParams ps) (dropZeroQtyArgs (ps.map (·.qty)) args) =
      selectOneArg? ps args := by
  induction ps generalizing args with
  | nil => rfl
  | cons p ps ih =>
    unfold nonZeroParams at ih ⊢
    cases args with
    | nil =>
      cases hq : p.qty <;> simp [List.filter_cons, dropZeroQtyArgs, selectOneArg?, hq]
    | cons a as =>
      cases hq : p.qty <;>
        simp [List.filter_cons, dropZeroQtyArgs, selectOneArg?, hq, ih]

theorem dropZeroQtyArgs_length_eq (ps : List LcnfParam) (args : List LcnfArg)
    (hlen : args.length = ps.length) :
    (dropZeroQtyArgs (ps.map (·.qty)) args).length = (nonZeroParams ps).length := by
  induction ps generalizing args with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    unfold nonZeroParams at ih ⊢
    cases args with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases hq : p.qty <;>
        simp [List.filter_cons, dropZeroQtyArgs, hq, ih as hlen]

end Trjitt.Lcnf
