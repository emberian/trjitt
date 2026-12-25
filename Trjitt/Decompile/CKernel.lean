-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Decompile.TokenKernel
import Trjitt.Decompile.EarlyKernel

/-!
# First-order C99 kernel AST, semantics, and header emitter

Standalone C headers (`include/trjitt_token_kernel.h` and `include/trjitt_early.h`) expose small
decision functions over machine words and word tables to host processes that do not link the Lean
runtime. Rather than scraping `lean -c` compiler output with regular expressions, each exported C
function is defined here as a typed first-order `CFn`, given an executable total semantics
`CFn.eval`, proved equal to the corresponding Lean kernel function (`TokenKernel.*`,
`EarlyKernel.*`), and printed deterministically as C99 `static inline` code by `CHeader.emit`.
-/

namespace Trjitt.Decompile.CKernel

/-- First-order scalar and word-table types of standalone C kernels. -/
inductive CType where
  | bool
  | u8
  | u64
  | table
  deriving DecidableEq, Repr

/-- Runtime values corresponding to `CType`. -/
inductive CVal where
  | bool (v : Bool)
  | u8 (v : UInt8)
  | u64 (v : UInt64)
  | table (v : ByteArray)

def CVal.ty : CVal → CType
  | .bool _ => .bool
  | .u8 _ => .u8
  | .u64 _ => .u64
  | .table _ => .table

/-- Binary operators with identical semantics in Lean (`Bool`/`UInt8`/`UInt64`) and C99. -/
inductive CBinOp where
  | andB
  | orB
  | eqU8
  | neU8
  | eqU64
  | neU64
  | ltU64
  | leU64
  | addU64
  | subU64
  deriving DecidableEq, Repr

/-- Pure first-order expressions over de-Bruijn-indexed local slots (`0` .. `env.length - 1`). -/
inductive CExpr where
  | var (idx : Nat)
  | litBool (v : Bool)
  | litU8 (v : UInt8)
  | litU64 (v : UInt64)
  | notB (e : CExpr)
  | bin (op : CBinOp) (lhs rhs : CExpr)
  | mux (cond t f : CExpr)
  | loadWord (tbl idx : CExpr)
  | call (fn : String) (args : List CExpr)
  deriving Repr

/-- Structured statements: local `const` bindings, branches, returns, and tail-loop steps. -/
inductive CStmt where
  | ret (e : CExpr)
  | let_ (name : String) (ty : CType) (val : CExpr) (body : CStmt)
  | ite (cond : CExpr) (thenBranch elseBranch : CStmt)
  | again (args : List CExpr)
  deriving Repr

/-- A standalone C99 `static inline` function specification. -/
structure CFn where
  name : String
  doc : String := ""
  params : List (String × CType)
  retTy : CType
  body : CStmt
  deriving Repr

/-- A standalone C99 header file containing one or more `CFn` definitions. -/
structure CHeader where
  guard : String
  about : String
  fns : List CFn
  deriving Repr

/-! ## Static typechecking -/

def CBinOp.sig : CBinOp → CType × CType × CType
  | .andB => (.bool, .bool, .bool)
  | .orB => (.bool, .bool, .bool)
  | .eqU8 => (.u8, .u8, .bool)
  | .neU8 => (.u8, .u8, .bool)
  | .eqU64 => (.u64, .u64, .bool)
  | .neU64 => (.u64, .u64, .bool)
  | .ltU64 => (.u64, .u64, .bool)
  | .leU64 => (.u64, .u64, .bool)
  | .addU64 => (.u64, .u64, .u64)
  | .subU64 => (.u64, .u64, .u64)

mutual
def CExpr.inferTy (sigs : List (String × List CType × CType)) (ctx : List CType) : CExpr → Option CType
  | .var idx => ctx[idx]?
  | .litBool _ => some .bool
  | .litU8 _ => some .u8
  | .litU64 _ => some .u64
  | .notB e =>
    match e.inferTy sigs ctx with
    | some .bool => some .bool
    | _ => none
  | .bin op a b =>
    let (ta, tb, tr) := op.sig
    match a.inferTy sigs ctx, b.inferTy sigs ctx with
    | some ta', some tb' => if ta' == ta && tb' == tb then some tr else none
    | _, _ => none
  | .mux c t f =>
    match c.inferTy sigs ctx, t.inferTy sigs ctx, f.inferTy sigs ctx with
    | some .bool, some tt, some tf => if tt == tf then some tt else none
    | _, _, _ => none
  | .loadWord tbl idx =>
    match tbl.inferTy sigs ctx, idx.inferTy sigs ctx with
    | some .table, some .u64 => some .u64
    | _, _ => none
  | .call fn args =>
    match sigs.lookup fn, inferArgTys sigs ctx args with
    | some (expected, ret), some actual => if actual == expected then some ret else none
    | _, _ => none

def inferArgTys (sigs : List (String × List CType × CType)) (ctx : List CType) :
    List CExpr → Option (List CType)
  | [] => some []
  | e :: es =>
    match e.inferTy sigs ctx, inferArgTys sigs ctx es with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

def CStmt.wf (sigs : List (String × List CType × CType)) (paramTys : List CType) (retTy : CType)
    (ctx : List CType) : CStmt → Bool
  | .ret e => e.inferTy sigs ctx == some retTy
  | .let_ _ ty val body =>
    val.inferTy sigs ctx == some ty && body.wf sigs paramTys retTy (ctx ++ [ty])
  | .ite c t f =>
    c.inferTy sigs ctx == some .bool && t.wf sigs paramTys retTy ctx && f.wf sigs paramTys retTy ctx
  | .again args => inferArgTys sigs ctx args == some paramTys

def CFn.sig (fn : CFn) : String × List CType × CType :=
  (fn.name, fn.params.map Prod.snd, fn.retTy)

def CFn.wf (sigs : List (String × List CType × CType)) (fn : CFn) : Bool :=
  let paramTys := fn.params.map Prod.snd
  fn.body.wf sigs paramTys fn.retTy paramTys

def CHeader.wf (hdr : CHeader) : Bool :=
  let rec go (sigs : List (String × List CType × CType)) : List CFn → Bool
    | [] => true
    | fn :: rest => fn.wf sigs && go (sigs ++ [fn.sig]) rest
  go [] hdr.fns

/-! ## Executable total semantics -/

abbrev Callees := List (String × (List CVal → Option CVal))

def lookupVar : List CVal → Nat → Option CVal
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: vs, i + 1 => lookupVar vs i

def pushVar : List CVal → CVal → List CVal
  | [], w => [w]
  | v :: vs, w => v :: pushVar vs w

def evalBin : CBinOp → CVal → CVal → Option CVal
  | .andB, .bool a, .bool b => some (.bool (a && b))
  | .orB, .bool a, .bool b => some (.bool (a || b))
  | .eqU8, .u8 a, .u8 b => some (.bool (a == b))
  | .neU8, .u8 a, .u8 b => some (.bool (a != b))
  | .eqU64, .u64 a, .u64 b => some (.bool (a == b))
  | .neU64, .u64 a, .u64 b => some (.bool (a != b))
  | .ltU64, .u64 a, .u64 b => some (.bool (decide (a < b)))
  | .leU64, .u64 a, .u64 b => some (.bool (decide (a ≤ b)))
  | .addU64, .u64 a, .u64 b => some (.u64 (a + b))
  | .subU64, .u64 a, .u64 b => some (.u64 (a - b))
  | _, _, _ => none

mutual
def evalExpr (callees : Callees) (env : List CVal) : CExpr → Option CVal
  | .var idx => lookupVar env idx
  | .litBool b => some (.bool b)
  | .litU8 x => some (.u8 x)
  | .litU64 x => some (.u64 x)
  | .notB e =>
    match evalExpr callees env e with
    | some (.bool b) => some (.bool (!b))
    | _ => none
  | .bin op a b =>
    match evalExpr callees env a, evalExpr callees env b with
    | some va, some vb => evalBin op va vb
    | _, _ => none
  | .mux c t f =>
    match evalExpr callees env c, evalExpr callees env t, evalExpr callees env f with
    | some (.bool b), some vt, some vf =>
      if vt.ty == vf.ty then some (if b then vt else vf) else none
    | _, _, _ => none
  | .loadWord tbl idx =>
    match evalExpr callees env tbl, evalExpr callees env idx with
    | some (.table b), some (.u64 i) => some (.u64 (EarlyKernel.word b i))
    | _, _ => none
  | .call fn args =>
    match callees.lookup fn, evalExprs callees env args with
    | some f, some vs => f vs
    | _, _ => none

def evalExprs (callees : Callees) (env : List CVal) : List CExpr → Option (List CVal)
  | [] => some []
  | e :: es =>
    match evalExpr callees env e, evalExprs callees env es with
    | some v, some vs => some (v :: vs)
    | _, _ => none
end

/-- One pass through a function body: either returns `.inl v` or tail-steps with `.inr nextArgs`. -/
def evalStmt (callees : Callees) (env : List CVal) : CStmt → Option (Sum CVal (List CVal))
  | .ret e => (evalExpr callees env e).map Sum.inl
  | .let_ _ ty val body =>
    match evalExpr callees env val with
    | some v => if v.ty == ty then evalStmt callees (pushVar env v) body else none
    | none => none
  | .ite c t f =>
    match evalExpr callees env c with
    | some (.bool b) => if b then evalStmt callees env t else evalStmt callees env f
    | _ => none
  | .again args => (evalExprs callees env args).map Sum.inr

def typesMatch : List CType → List CVal → Bool
  | [], [] => true
  | t :: ts, v :: vs => (v.ty == t) && typesMatch ts vs
  | _, _ => false

def CFn.run (callees : Callees) (fn : CFn) : Nat → List CVal → Option CVal
  | 0, _ => none
  | fuel + 1, args =>
    if !typesMatch (fn.params.map Prod.snd) args then none
    else
      match evalStmt callees args fn.body with
      | some (.inl res) => if res.ty == fn.retTy then some res else none
      | some (.inr nextArgs) => fn.run callees fuel nextArgs
      | none => none

/-- Default fuel covers the entire 64-bit word space (`2^64 + 1` steps). -/
def CFn.eval (callees : Callees) (fn : CFn) (args : List CVal) : Option CVal :=
  fn.run callees (UInt64.size + 1) args

theorem CFn.eval_of_inl (callees : Callees) (fn : CFn) (args : List CVal) (res : CVal)
    (ht : typesMatch (fn.params.map Prod.snd) args = true)
    (hb : evalStmt callees args fn.body = some (.inl res))
    (hr : (res.ty == fn.retTy) = true) :
    fn.eval callees args = some res := by
  unfold CFn.eval CFn.run
  rw [ht, hb]
  dsimp only
  rw [hr]
  rfl

/-! ## Deterministic C99 emitter (zero regexes) -/

def CType.emit : CType → String
  | .bool => "uint8_t"
  | .u8 => "uint8_t"
  | .u64 => "uint64_t"
  | .table => "uint64_t const *"

def CType.emitDecl (ty : CType) (name : String) : String :=
  match ty with
  | .table => s!"uint64_t const *{name}"
  | _ => s!"{ty.emit} {name}"

def CBinOp.emit : CBinOp → String
  | .andB => "&&"
  | .orB => "||"
  | .eqU8 | .eqU64 => "=="
  | .neU8 | .neU64 => "!="
  | .ltU64 => "<"
  | .leU64 => "<="
  | .addU64 => "+"
  | .subU64 => "-"

mutual
def emitExpr (ctx : Array (String × CType)) : CExpr → String
  | .var idx =>
    let (name, ty) := ctx.getD idx ("_bad", .u64)
    if ty == .bool then s!"({name} != 0U)" else name
  | .litBool false => "0U"
  | .litBool true => "1U"
  | .litU8 x => s!"((uint8_t){x.toNat}U)"
  | .litU64 x => s!"{x.toNat}ULL"
  | .notB e => s!"(!{emitExpr ctx e})"
  | .bin op a b => s!"({emitExpr ctx a} {op.emit} {emitExpr ctx b})"
  | .mux c t f => s!"({emitExpr ctx c} ? {emitExpr ctx t} : {emitExpr ctx f})"
  | .loadWord tbl idx => s!"{emitExpr ctx tbl}[{emitExpr ctx idx}]"
  | .call fn args => s!"{fn}({", ".intercalate (emitArgs ctx args)})"

def emitArgs (ctx : Array (String × CType)) : List CExpr → List String
  | [] => []
  | e :: es => emitExpr ctx e :: emitArgs ctx es
end

/-- Emit an expression without outer parentheses where surrounding C syntax already frames it. -/
def emitBare (ctx : Array (String × CType)) : CExpr → String
  | .var idx =>
    let (name, ty) := ctx.getD idx ("_bad", .u64)
    if ty == .bool then s!"{name} != 0U" else name
  | .notB e => s!"!{emitExpr ctx e}"
  | .bin op a b => s!"{emitExpr ctx a} {op.emit} {emitExpr ctx b}"
  | .mux c t f => s!"{emitExpr ctx c} ? {emitExpr ctx t} : {emitExpr ctx f}"
  | e => emitExpr ctx e

def CStmt.hasAgain : CStmt → Bool
  | .ret _ => false
  | .let_ _ _ _ body => body.hasAgain
  | .ite _ t f => t.hasAgain || f.hasAgain
  | .again _ => true

private def indent (n : Nat) : String :=
  String.ofList (List.replicate (n * 4) ' ')

private def emitTypedRhs (ctx : Array (String × CType)) (ty : CType) (e : CExpr) : String :=
  match ty with
  | .bool | .u8 => s!"(uint8_t)({emitBare ctx e})"
  | _ => emitBare ctx e

def emitStmt (params : Array (String × CType)) (retTy : CType) (ctx : Array (String × CType))
    (depth : Nat) : CStmt → String
  | .ret e =>
    s!"{indent depth}return {emitTypedRhs ctx retTy e};\n"
  | .let_ name ty val body =>
    let rhs := emitTypedRhs ctx ty val
    s!"{indent depth}const {ty.emitDecl name} = {rhs};\n" ++
      emitStmt params retTy (ctx.push (name, ty)) depth body
  | .ite c t f =>
    s!"{indent depth}if ({emitBare ctx c}) \{\n" ++
      emitStmt params retTy ctx (depth + 1) t ++
      s!"{indent depth}} else \{\n" ++
      emitStmt params retTy ctx (depth + 1) f ++
      s!"{indent depth}}\n"
  | .again args =>
    Id.run do
      let argArr := args.toArray
      let mut decls := ""
      let mut assigns := ""
      for h : j in [:params.size] do
        let (pname, pty) := params[j]
        let arg := argArr.getD j (.var j)
        match arg with
        | .var k =>
          if k != j then
            let tmp := s!"_next_{pname}"
            decls := decls ++ s!"{indent depth}const {pty.emitDecl tmp} = {emitTypedRhs ctx pty arg};\n"
            assigns := assigns ++ s!"{indent depth}{pname} = {tmp};\n"
        | _ =>
          let tmp := s!"_next_{pname}"
          decls := decls ++ s!"{indent depth}const {pty.emitDecl tmp} = {emitTypedRhs ctx pty arg};\n"
          assigns := assigns ++ s!"{indent depth}{pname} = {tmp};\n"
      return decls ++ assigns ++ s!"{indent depth}continue;\n"

def CFn.emit (fn : CFn) : String :=
  let paramArr := fn.params.toArray
  let paramsStr :=
    if fn.params.isEmpty then "void"
    else ", ".intercalate (fn.params.map fun (n, t) => t.emitDecl n)
  let docPrefix := if fn.doc.isEmpty then "" else fn.doc ++ "\n"
  let bodyStr :=
    if fn.body.hasAgain then
      "    for (;;) {\n" ++ emitStmt paramArr fn.retTy paramArr 2 fn.body ++ "    }\n"
    else
      emitStmt paramArr fn.retTy paramArr 1 fn.body
  s!"{docPrefix}static inline {fn.retTy.emit} {fn.name}({paramsStr}) \{\n{bodyStr}}"

def CHeader.emit (hdr : CHeader) : String :=
  let fnBlocks := "\n\n".intercalate (hdr.fns.map CFn.emit)
  s!"/* SPDX-License-Identifier: Apache-2.0 */\n{hdr.about}\n#ifndef {hdr.guard}\n#define {hdr.guard}\n\n#include <stdint.h>\n\n{fnBlocks}\n\n#endif\n"

/-! ## TokenKernel specifications and equivalence theorems -/

section Token

/-- Left-associative boolean conjunction chain, matching Lean's `&&` (`infixl:35`). -/
private def andChain : List CExpr → CExpr
  | [] => .litBool true
  | x :: xs => xs.foldl (.bin .andB) x

def tokenBaseParams : List (String × CType) :=
  [ ("signer", .bool), ("src_writable", .bool), ("dst_writable", .bool),
    ("src_len", .u64), ("dst_len", .u64), ("auth_len", .u64),
    ("sm0", .u64), ("sm1", .u64), ("sm2", .u64), ("sm3", .u64),
    ("so0", .u64), ("so1", .u64), ("so2", .u64), ("so3", .u64),
    ("have", .u64), ("del0", .u64),
    ("del_tag", .u8), ("state", .u8), ("native", .u8),
    ("dm0", .u64), ("dm1", .u64), ("dm2", .u64), ("dm3", .u64),
    ("dst_state", .u8),
    ("ak0", .u64), ("ak1", .u64), ("ak2", .u64), ("ak3", .u64),
    ("src_lamports", .u64), ("dst_lamports", .u64),
    ("tag", .u8), ("ix_len", .u64), ("amount", .u64) ]

def tokenCheckedExtraParams : List (String × CType) :=
  [ ("mint_len", .u64),
    ("mk0", .u64), ("mk1", .u64), ("mk2", .u64), ("mk3", .u64),
    ("mint_init", .u8), ("mint_decimals", .u8), ("decimals", .u8) ]

def movableExpr : CExpr :=
  andChain
    [ .var 0, .var 1, .var 2,
      .bin .eqU64 (.var 3) (.litU64 165),
      .bin .eqU64 (.var 4) (.litU64 165),
      .bin .neU64 (.var 5) (.litU64 355),
      .bin .leU64 (.var 5) (.litU64 10485760),
      .bin .eqU8 (.var 17) (.litU8 1),
      .bin .eqU8 (.var 23) (.litU8 1),
      .bin .leU64 (.var 32) (.var 14),
      .bin .eqU64 (.var 6) (.var 19),
      .bin .eqU64 (.var 7) (.var 20),
      .bin .eqU64 (.var 8) (.var 21),
      .bin .eqU64 (.var 9) (.var 22),
      .bin .eqU64 (.var 10) (.var 24),
      .bin .eqU64 (.var 11) (.var 25),
      .bin .eqU64 (.var 12) (.var 26),
      .bin .eqU64 (.var 13) (.var 27),
      .bin .orB (.bin .neU8 (.var 16) (.litU8 1)) (.bin .neU64 (.var 15) (.var 24)),
      .bin .orB (.bin .neU8 (.var 18) (.litU8 1))
        (.bin .andB (.bin .leU64 (.var 32) (.var 28))
          (.bin .leU64 (.var 29) (.bin .subU64 (.litU64 18446744073709551615) (.var 32)))) ]

def costExpr (checked : Bool) : CExpr :=
  .bin .addU64
    (.mux (.bin .eqU64 (.var 32) (.litU64 0))
      (.litU64 (if checked then 122 else 94))
      (.bin .addU64
        (.litU64 (if checked then 105 else 76))
        (.mux (.bin .eqU8 (.var 18) (.litU8 1)) (.litU64 7) (.litU64 0))))
    (.mux (.bin .eqU8 (.var 16) (.litU8 1)) (.litU64 2) (.litU64 0))

def transferFn : CFn where
  name := "trjitt_token_transfer_cost"
  params := tokenBaseParams
  retTy := .u64
  body :=
    .ite
      (andChain
        [ movableExpr,
          .bin .eqU8 (.var 30) (.litU8 3),
          .bin .leU64 (.litU64 9) (.var 31),
          .bin .leU64 (.var 31) (.litU64 10485760) ])
      (.ret (costExpr false))
      (.ret (.litU64 0))

def transferCheckedFn : CFn where
  name := "trjitt_token_transfer_checked_cost"
  params := tokenBaseParams ++ tokenCheckedExtraParams
  retTy := .u64
  body :=
    .ite
      (andChain
        [ movableExpr,
          .bin .eqU8 (.var 30) (.litU8 12),
          .bin .leU64 (.litU64 10) (.var 31),
          .bin .leU64 (.var 31) (.litU64 10485760),
          .bin .eqU64 (.var 33) (.litU64 82),
          .bin .eqU64 (.var 34) (.var 6),
          .bin .eqU64 (.var 35) (.var 7),
          .bin .eqU64 (.var 36) (.var 8),
          .bin .eqU64 (.var 37) (.var 9),
          .bin .eqU8 (.var 38) (.litU8 1),
          .bin .eqU8 (.var 40) (.var 39) ])
      (.ret (costExpr true))
      (.ret (.litU64 0))

def tokenHeader : CHeader where
  guard := "TRJITT_TOKEN_KERNEL_H"
  about := "/* Written by scripts/kernel_c.py from Trjitt/Decompile/CKernel.lean. Do not edit.\n * What the answers mean is `transfer_instr` and `checked_instr` in Trjitt/Decompile/VerifiedTokenFastPath.lean. */"
  fns := [transferFn, transferCheckedFn]

theorem tokenHeader_wf : tokenHeader.wf = true := rfl

theorem transferFn_sound
    (signer srcWritable dstWritable : Bool) (srcLen dstLen authLen : UInt64)
    (sm0 sm1 sm2 sm3 so0 so1 so2 so3 have_ del0 : UInt64) (delTag state native : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState : UInt8) (ak0 ak1 ak2 ak3 : UInt64)
    (srcLamports dstLamports : UInt64) (tag : UInt8) (ixLen amount : UInt64) :
    transferFn.eval []
      [ .bool signer, .bool srcWritable, .bool dstWritable,
        .u64 srcLen, .u64 dstLen, .u64 authLen,
        .u64 sm0, .u64 sm1, .u64 sm2, .u64 sm3,
        .u64 so0, .u64 so1, .u64 so2, .u64 so3,
        .u64 have_, .u64 del0, .u8 delTag, .u8 state, .u8 native,
        .u64 dm0, .u64 dm1, .u64 dm2, .u64 dm3, .u8 dstState,
        .u64 ak0, .u64 ak1, .u64 ak2, .u64 ak3,
        .u64 srcLamports, .u64 dstLamports,
        .u8 tag, .u64 ixLen, .u64 amount ] =
    some (.u64 (TokenKernel.transfer signer srcWritable dstWritable srcLen dstLen authLen
      sm0 sm1 sm2 sm3 so0 so1 so2 so3 have_ del0 delTag state native
      dm0 dm1 dm2 dm3 dstState ak0 ak1 ak2 ak3 srcLamports dstLamports tag ixLen amount)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold TokenKernel.transfer TokenKernel.movable TokenKernel.cost
    dsimp only [transferFn, movableExpr, costExpr, andChain, List.foldl, lookupVar, evalStmt,
      evalExpr, evalBin, Option.map]
    cases (amount == 0) <;> cases (delTag == 1) <;> cases (native == 1) <;>
      (dsimp only [CVal.ty]; split <;> rfl)
  · rfl

theorem transferCheckedFn_sound
    (signer srcWritable dstWritable : Bool) (srcLen dstLen authLen : UInt64)
    (sm0 sm1 sm2 sm3 so0 so1 so2 so3 have_ del0 : UInt64) (delTag state native : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState : UInt8) (ak0 ak1 ak2 ak3 : UInt64)
    (srcLamports dstLamports : UInt64) (tag : UInt8) (ixLen amount : UInt64)
    (mintLen mk0 mk1 mk2 mk3 : UInt64) (mintInit mintDecimals decimals : UInt8) :
    transferCheckedFn.eval []
      [ .bool signer, .bool srcWritable, .bool dstWritable,
        .u64 srcLen, .u64 dstLen, .u64 authLen,
        .u64 sm0, .u64 sm1, .u64 sm2, .u64 sm3,
        .u64 so0, .u64 so1, .u64 so2, .u64 so3,
        .u64 have_, .u64 del0, .u8 delTag, .u8 state, .u8 native,
        .u64 dm0, .u64 dm1, .u64 dm2, .u64 dm3, .u8 dstState,
        .u64 ak0, .u64 ak1, .u64 ak2, .u64 ak3,
        .u64 srcLamports, .u64 dstLamports,
        .u8 tag, .u64 ixLen, .u64 amount,
        .u64 mintLen, .u64 mk0, .u64 mk1, .u64 mk2, .u64 mk3,
        .u8 mintInit, .u8 mintDecimals, .u8 decimals ] =
    some (.u64 (TokenKernel.transferChecked signer srcWritable dstWritable srcLen dstLen authLen
      sm0 sm1 sm2 sm3 so0 so1 so2 so3 have_ del0 delTag state native
      dm0 dm1 dm2 dm3 dstState ak0 ak1 ak2 ak3 srcLamports dstLamports tag ixLen amount
      mintLen mk0 mk1 mk2 mk3 mintInit mintDecimals decimals)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold TokenKernel.transferChecked TokenKernel.movable TokenKernel.cost
    dsimp only [transferCheckedFn, movableExpr, costExpr, andChain, List.foldl, lookupVar,
      evalStmt, evalExpr, evalBin, Option.map]
    cases (amount == 0) <;> cases (delTag == 1) <;> cases (native == 1) <;>
      (dsimp only [CVal.ty]; split <;> rfl)
  · rfl

end Token

/-! ## EarlyKernel specifications and equivalence theorems -/

section Early

def differFn : CFn where
  name := "trjitt_early_differ"
  doc := "/* The first index from i on, and below n, at which the tables differ, or UINT64_MAX. */"
  params := [("a", .table), ("b", .table), ("n", .u64), ("i", .u64)]
  retTy := .u64
  body :=
    .ite (.bin .ltU64 (.var 3) (.var 2))
      (.ite (.bin .eqU64 (.loadWord (.var 0) (.var 3)) (.loadWord (.var 1) (.var 3)))
        (.again [.var 0, .var 1, .var 2, .bin .addU64 (.var 3) (.litU64 1)])
        (.ret (.var 3)))
      (.ret (.litU64 EarlyKernel.none_))

def changedFn : CFn where
  name := "trjitt_early_changed"
  doc := "/* Which of the n accounts that the transaction names, the fee payer first, has not the name that the run saw. 0 only if\n * the fee payer is the only one. UINT64_MAX: every account has its name, and the result may be taken as it is. */"
  params := [("name", .table), ("now", .table), ("n", .u64)]
  retTy := .u64
  body :=
    .let_ "i" .u64 (.call "trjitt_early_differ" [.var 0, .var 1, .var 2, .litU64 1])
      (.ite (.bin .neU64 (.var 3) (.litU64 EarlyKernel.none_))
        (.ret (.var 3))
        (.ite (.bin .neU64 (.var 2) (.litU64 0))
          (.ite (.bin .neU64 (.loadWord (.var 0) (.litU64 0)) (.loadWord (.var 1) (.litU64 0)))
            (.ret (.litU64 0))
            (.ret (.litU64 EarlyKernel.none_)))
          (.ret (.litU64 EarlyKernel.none_))))

def leastFn : CFn where
  name := "trjitt_early_least"
  doc := "/* The room of a balance: the least and the most that it may have been when the run began, for every question about it to\n * be answered as it was. A run begins with 0 and UINT64_MAX. For each question whether there is at least x, when there was\n * `now` and the run had begun with `start`: least = trjitt_early_least(least, start, now, x), and most likewise, whatever\n * the answer was. Whether d > 0 can be added is the question x = 0 - d. When the run sees the balance itself, both become\n * `start`. */"
  params := [("lo", .u64), ("start", .u64), ("now", .u64), ("x", .u64)]
  retTy := .u64
  body :=
    .ite (.bin .ltU64 (.var 2) (.var 3))
      (.ret (.var 0))
      (.let_ "rem" .u64 (.bin .subU64 (.var 2) (.var 3))
        (.ite (.bin .leU64 (.var 1) (.var 4))
          (.ret (.var 0))
          (.let_ "need" .u64 (.bin .subU64 (.var 1) (.var 4))
            (.ite (.bin .ltU64 (.var 0) (.var 5))
              (.ret (.var 5))
              (.ret (.var 0))))))

def mostFn : CFn where
  name := "trjitt_early_most"
  params := [("hi", .u64), ("start", .u64), ("now", .u64), ("x", .u64)]
  retTy := .u64
  body :=
    .ite (.bin .leU64 (.var 3) (.var 2))
      (.ret (.var 0))
      (.let_ "gap" .u64 (.bin .subU64 (.bin .subU64 (.var 3) (.var 2)) (.litU64 1))
        (.ite (.bin .leU64 (.bin .subU64 (.litU64 EarlyKernel.none_) (.var 1)) (.var 4))
          (.ret (.var 0))
          (.let_ "cap" .u64 (.bin .addU64 (.var 1) (.var 4))
            (.ite (.bin .ltU64 (.var 5) (.var 0))
              (.ret (.var 5))
              (.ret (.var 0))))))

def payerFn : CFn where
  name := "trjitt_early_payer"
  doc := "/* changed answered 0: may the result be taken? `same`, 0 or 1: owner, flags, length and data are as the run saw them.\n * `balance`: what there is now. */"
  params := [("same", .bool), ("lo", .u64), ("hi", .u64), ("balance", .u64)]
  retTy := .bool
  body :=
    .ret (.bin .andB (.bin .andB (.var 0) (.bin .leU64 (.var 1) (.var 3)))
      (.bin .leU64 (.var 3) (.var 2)))

def balanceFn : CFn where
  name := "trjitt_early_balance"
  doc := "/* And the balance to store, when the run began with `start` and left `left`. Also for a transaction that failed: `left` is\n * then what the fee left. */"
  params := [("start", .u64), ("left", .u64), ("now", .u64)]
  retTy := .u64
  body :=
    .ret (.bin .addU64 (.var 2) (.bin .subU64 (.var 1) (.var 0)))

def differOvFn : CFn where
  name := "trjitt_early_differ_ov"
  doc := "/* Like trjitt_early_differ, but an entry with name[j] == UINT64_MAX - 1 (overlay-fed from an uncommitted predecessor or\n * predicted sysvar) holds iff ov_eq[j] != 0. */"
  params := [("name", .table), ("now", .table), ("ov_eq", .table), ("n", .u64), ("i", .u64)]
  retTy := .u64
  body :=
    .ite (.bin .ltU64 (.var 4) (.var 3))
      (.ite (.mux (.bin .eqU64 (.loadWord (.var 0) (.var 4)) (.litU64 EarlyKernel.overlay_))
                  (.bin .neU64 (.loadWord (.var 2) (.var 4)) (.litU64 0))
                  (.bin .eqU64 (.loadWord (.var 0) (.var 4)) (.loadWord (.var 1) (.var 4))))
        (.again [.var 0, .var 1, .var 2, .var 3, .bin .addU64 (.var 4) (.litU64 1)])
        (.ret (.var 4)))
      (.ret (.litU64 EarlyKernel.none_))

def changedOvFn : CFn where
  name := "trjitt_early_changed_ov"
  doc := "/* Which of the n accounts (some possibly overlay-fed with name[i] == UINT64_MAX - 1 and witness ov_eq[i]) does not hold.\n * 0 only if the fee payer is the only one. UINT64_MAX: every account holds (`all_take_ov` / `first_take_ov`). */"
  params := [("name", .table), ("now", .table), ("ov_eq", .table), ("n", .u64)]
  retTy := .u64
  body :=
    .let_ "i" .u64 (.call "trjitt_early_differ_ov" [.var 0, .var 1, .var 2, .var 3, .litU64 1])
      (.ite (.bin .neU64 (.var 4) (.litU64 EarlyKernel.none_))
        (.ret (.var 4))
        (.ite (.bin .neU64 (.var 3) (.litU64 0))
          (.ite (.notB (.mux (.bin .eqU64 (.loadWord (.var 0) (.litU64 0)) (.litU64 EarlyKernel.overlay_))
                             (.bin .neU64 (.loadWord (.var 2) (.litU64 0)) (.litU64 0))
                             (.bin .eqU64 (.loadWord (.var 0) (.litU64 0)) (.loadWord (.var 1) (.litU64 0)))))
            (.ret (.litU64 0))
            (.ret (.litU64 EarlyKernel.none_)))
          (.ret (.litU64 EarlyKernel.none_))))

def earlyHeader : CHeader where
  guard := "TRJITT_EARLY_H"
  about := "/* Written by scripts/kernel_c.py from Trjitt/Decompile/CKernel.lean. Do not edit.\n *\n * A transaction ran before its turn, on copies of its accounts. May its result be taken at the turn?\n *\n *   i = trjitt_early_changed(names of the copies, names now, n);\n *   if (i == UINT64_MAX) store the accounts as the run left them;\n *   else if (i == 0 && trjitt_early_payer(same, least, most, balance now))\n *     store them so, with trjitt_early_balance(start, left, balance now) for the fee payer;\n *   else run the transaction.\n *\n * `all_take` / `first_take` (and `all_take_ov` / `first_take_ov` for overlay-fed inputs with name[i] == UINT64_MAX - 1)\n * in Trjitt/Decompile/EarlyKernelSound.lean: this is what running it now gives. The caller answers for the rest, which is\n * `Named` / `NamedOv` and `Noted` there and `VersionTurn` in EarlyHost.lean:\n *   - an account with the same name is the same account, an overlay-fed account with ov_eq[i] != 0 is byte-for-byte equal\n *     to the account now, and all that the run read is an account in the table or fixed for the block. The status cache and\n *     the limits of the block are asked at the turn;\n *   - every question about the fee payer's balance is in the room, and so is everything else that saw it, a line in a log\n *     among it. A question that every balance answers alike, such as whether two sums that both have it in them are equal,\n *     need not be;\n *   - at the end of the run, with `left`, the questions x = 0 and x = 1 are too, or the rent minimum for 1: an account\n *     that is left with nothing is gone, its owner and data with it.\n * No allocation, no lock, no state. tests/early_kernel.c holds it against the definitions of EarlyRun.lean. */"
  fns := [differFn, changedFn, differOvFn, changedOvFn, leastFn, mostFn, payerFn, balanceFn]

theorem earlyHeader_wf : earlyHeader.wf = true := rfl

def earlyCallees : Callees :=
  [ ("trjitt_early_differ", differFn.eval []),
    ("trjitt_early_differ_ov", differOvFn.eval []) ]

theorem differOvFn_run (name now ovEq : ByteArray) (n : UInt64) :
    ∀ (k : Nat) (i : UInt64) (fuel : Nat), n.toNat - i.toNat = k → k < fuel →
      differOvFn.run [] fuel [.table name, .table now, .table ovEq, .u64 n, .u64 i] =
        some (.u64 (EarlyKernel.differOv name now ovEq n i)) := by
  intro k
  induction k with
  | zero =>
    intro i fuel hk hf
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hn : ¬ i < n := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [EarlyKernel.differOv, dite_eq_right hn]
    simp [CFn.run, differOvFn, typesMatch, CVal.ty, lookupVar, evalStmt, evalExpr, evalBin, hn]
  | succ k ih =>
    intro i fuel hk hf
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hi : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hs : (i + 1).toNat = i.toNat + 1 := by
      have h1 := UInt64.lt_iff_toNat_lt.mp hi
      have h2 := n.toNat_lt
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
    rw [EarlyKernel.differOv, dite_eq_left hi]
    have hcond :
        evalExpr [] [.table name, .table now, .table ovEq, .u64 n, .u64 i]
          (.mux (.bin .eqU64 (.loadWord (.var 0) (.var 4)) (.litU64 EarlyKernel.overlay_))
                (.bin .neU64 (.loadWord (.var 2) (.var 4)) (.litU64 0))
                (.bin .eqU64 (.loadWord (.var 0) (.var 4)) (.loadWord (.var 1) (.var 4)))) =
        some (.bool (EarlyKernel.acctOk name now ovEq i)) := by
      unfold EarlyKernel.acctOk
      dsimp only [evalExpr, lookupVar, evalBin, CVal.ty]
      cases (EarlyKernel.word name i == EarlyKernel.overlay_) <;> rfl
    cases hok : EarlyKernel.acctOk name now ovEq i with
    | true =>
      rw [ite_eq_left rfl]
      have hstep :
          differOvFn.run [] (fuel + 1) [.table name, .table now, .table ovEq, .u64 n, .u64 i] =
            differOvFn.run [] fuel [.table name, .table now, .table ovEq, .u64 n, .u64 (i + 1)] := by
        rw [CFn.run]
        have htm : typesMatch (differOvFn.params.map Prod.snd)
            [.table name, .table now, .table ovEq, .u64 n, .u64 i] = true := rfl
        have hlt : evalExpr [] [.table name, .table now, .table ovEq, .u64 n, .u64 i]
            (.bin .ltU64 (.var 4) (.var 3)) = some (.bool true) := by
          simp [evalExpr, lookupVar, evalBin, hi]
        rw [htm]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, differOvFn, evalStmt]
        rw [hlt]; simp only [↓reduceIte]
        rw [hcond, hok]; simp only [↓reduceIte, evalExprs, evalExpr, lookupVar, evalBin, Option.map]
      rw [hstep]
      exact ih (i + 1) fuel (by omega) (by omega)
    | false =>
      rw [ite_eq_right (by decide)]
      rw [CFn.run]
      have htm : typesMatch (differOvFn.params.map Prod.snd)
          [.table name, .table now, .table ovEq, .u64 n, .u64 i] = true := rfl
      have hlt : evalExpr [] [.table name, .table now, .table ovEq, .u64 n, .u64 i]
          (.bin .ltU64 (.var 4) (.var 3)) = some (.bool true) := by
        simp [evalExpr, lookupVar, evalBin, hi]
      rw [htm]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, differOvFn, evalStmt]
      rw [hlt]; simp only [↓reduceIte]
      rw [hcond, hok]; simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, lookupVar, Option.map, CVal.ty, beq_self_eq_true]

theorem differOvFn_sound (name now ovEq : ByteArray) (n i : UInt64) :
    differOvFn.eval [] [.table name, .table now, .table ovEq, .u64 n, .u64 i] =
      some (.u64 (EarlyKernel.differOv name now ovEq n i)) :=
  differOvFn_run name now ovEq n (n.toNat - i.toNat) i (UInt64.size + 1) rfl
    (Nat.lt_of_le_of_lt (Nat.sub_le n.toNat i.toNat) (Nat.lt_succ_of_lt n.toNat_lt))

theorem changedOvFn_sound (name now ovEq : ByteArray) (n : UInt64) :
    changedOvFn.eval earlyCallees [.table name, .table now, .table ovEq, .u64 n] =
      some (.u64 (EarlyKernel.changedOv name now ovEq n)) := by
  apply CFn.eval_of_inl
  · rfl
  · have hcall :
        evalExpr earlyCallees [.table name, .table now, .table ovEq, .u64 n]
          (.call "trjitt_early_differ_ov" [.var 0, .var 1, .var 2, .var 3, .litU64 1]) =
        some (.u64 (EarlyKernel.differOv name now ovEq n 1)) :=
      differOvFn_sound name now ovEq n 1
    unfold changedOvFn EarlyKernel.changedOv
    dsimp only [evalStmt]
    rw [hcall]
    dsimp only [CVal.ty, pushVar, lookupVar, evalStmt, evalExpr, evalBin, Option.map]
    unfold EarlyKernel.acctOk
    cases (EarlyKernel.differOv name now ovEq n 1 != EarlyKernel.none_) <;>
      cases (n != 0) <;>
      cases (EarlyKernel.word name 0 == EarlyKernel.overlay_) <;>
      cases (EarlyKernel.word ovEq 0 != 0) <;>
      cases (EarlyKernel.word name 0 == EarlyKernel.word now 0) <;> rfl
  · rfl

theorem differFn_run (a b : ByteArray) (n : UInt64) :
    ∀ (k : Nat) (i : UInt64) (fuel : Nat), n.toNat - i.toNat = k → k < fuel →
      differFn.run [] fuel [.table a, .table b, .u64 n, .u64 i] =
        some (.u64 (EarlyKernel.differ a b n i)) := by
  intro k
  induction k with
  | zero =>
    intro i fuel hk hf
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hn : ¬ i < n := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [EarlyKernel.differ, dite_eq_right hn]
    simp [CFn.run, differFn, typesMatch, CVal.ty, lookupVar, evalStmt, evalExpr, evalBin, hn]
  | succ k ih =>
    intro i fuel hk hf
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hi : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hs : (i + 1).toNat = i.toNat + 1 := by
      have h1 := UInt64.lt_iff_toNat_lt.mp hi
      have h2 := n.toNat_lt
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
    rw [EarlyKernel.differ, dite_eq_left hi]
    by_cases hw : (EarlyKernel.word a i == EarlyKernel.word b i) = true
    · rw [ite_eq_left hw]
      simpa [CFn.run, differFn, typesMatch, CVal.ty, lookupVar, evalStmt, evalExpr, evalExprs,
        evalBin, hi, hw] using ih (i + 1) fuel (by omega) (by omega)
    · rw [ite_eq_right hw]
      have hwf : (EarlyKernel.word a i == EarlyKernel.word b i) = false :=
        Bool.eq_false_iff.mpr hw
      simp [CFn.run, differFn, typesMatch, CVal.ty, lookupVar, evalStmt, evalExpr, evalBin, hi, hwf]

theorem differFn_sound (a b : ByteArray) (n i : UInt64) :
    differFn.eval [] [.table a, .table b, .u64 n, .u64 i] =
      some (.u64 (EarlyKernel.differ a b n i)) :=
  differFn_run a b n (n.toNat - i.toNat) i (UInt64.size + 1) rfl
    (Nat.lt_of_le_of_lt (Nat.sub_le n.toNat i.toNat) (Nat.lt_succ_of_lt n.toNat_lt))

theorem changedFn_sound (name now : ByteArray) (n : UInt64) :
    changedFn.eval earlyCallees [.table name, .table now, .u64 n] =
      some (.u64 (EarlyKernel.changed name now n)) := by
  apply CFn.eval_of_inl
  · rfl
  · have hcall :
        evalExpr earlyCallees [.table name, .table now, .u64 n]
          (.call "trjitt_early_differ" [.var 0, .var 1, .var 2, .litU64 1]) =
        some (.u64 (EarlyKernel.differ name now n 1)) :=
      differFn_sound name now n 1
    unfold changedFn EarlyKernel.changed
    dsimp only [evalStmt]
    rw [hcall]
    dsimp only [CVal.ty, pushVar, lookupVar, evalStmt, evalExpr, evalBin, Option.map]
    cases (EarlyKernel.differ name now n 1 != EarlyKernel.none_) <;>
      cases (n != 0) <;>
      cases (EarlyKernel.word name 0 != EarlyKernel.word now 0) <;> rfl
  · rfl

theorem leastFn_sound (lo start now x : UInt64) :
    leastFn.eval [] [.u64 lo, .u64 start, .u64 now, .u64 x] =
      some (.u64 (EarlyKernel.least lo start now x)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold EarlyKernel.least
    dsimp only [leastFn, CVal.ty, pushVar, lookupVar, evalStmt, evalExpr, evalBin, Option.map]
    by_cases h1 : now < x
    · simp [h1]
    · by_cases h2 : start ≤ now - x
      · simp [h1, h2]
      · by_cases h3 : lo < start - (now - x)
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  · rfl

theorem mostFn_sound (hi start now x : UInt64) :
    mostFn.eval [] [.u64 hi, .u64 start, .u64 now, .u64 x] =
      some (.u64 (EarlyKernel.most hi start now x)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold EarlyKernel.most
    dsimp only [mostFn, CVal.ty, pushVar, lookupVar, evalStmt, evalExpr, evalBin, Option.map]
    by_cases h1 : x ≤ now
    · simp [h1]
    · by_cases h2 : EarlyKernel.none_ - start ≤ x - now - 1
      · simp [h1, h2]
      · by_cases h3 : start + (x - now - 1) < hi
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  · rfl

theorem payerFn_sound (same : Bool) (lo hi balance : UInt64) :
    payerFn.eval [] [.bool same, .u64 lo, .u64 hi, .u64 balance] =
      some (.bool (EarlyKernel.payer same lo hi balance)) := rfl

theorem balanceFn_sound (start left now : UInt64) :
    balanceFn.eval [] [.u64 start, .u64 left, .u64 now] =
      some (.u64 (EarlyKernel.balance start left now)) := rfl

end Early

/-! ## CLI entry point for `scripts/kernel_c.py` -/

def generatedHeaders : List (System.FilePath × CHeader) :=
  [ ("include/trjitt_token_kernel.h", tokenHeader),
    ("include/trjitt_early.h", earlyHeader) ]

def cli (args : List String) : IO UInt32 := do
  let checkOnly := args.contains "--check"
  let mut stale : List String := []
  for (path, hdr) in generatedHeaders do
    let expected := hdr.emit
    if checkOnly then
      if !(← path.pathExists) || (← IO.FS.readFile path) != expected then
        stale := stale ++ [s!"{path} does not match Trjitt/Decompile/CKernel.lean"]
    else
      IO.FS.writeFile path expected
      IO.println s!"{path}: {(expected.splitOn "\n").length - 1} lines"
  if !stale.isEmpty then
    for msg in stale do
      IO.eprintln msg
    return 1
  if checkOnly then
    IO.println "the headers of the kernels are up to date"
  return 0

#trjitt_verify_axioms tokenHeader_wf
#trjitt_verify_axioms transferFn_sound
#trjitt_verify_axioms transferCheckedFn_sound
#trjitt_verify_axioms earlyHeader_wf
#trjitt_verify_axioms differFn_sound
#trjitt_verify_axioms changedFn_sound
#trjitt_verify_axioms differOvFn_sound
#trjitt_verify_axioms changedOvFn_sound
#trjitt_verify_axioms leastFn_sound
#trjitt_verify_axioms mostFn_sound
#trjitt_verify_axioms payerFn_sound
#trjitt_verify_axioms balanceFn_sound

end Trjitt.Decompile.CKernel
