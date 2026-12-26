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
  | andU64
  | orU64
  | xorU64
  | shlU64
  | shrU64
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
  | .andU64 => (.u64, .u64, .u64)
  | .orU64 => (.u64, .u64, .u64)
  | .xorU64 => (.u64, .u64, .u64)
  | .shlU64 => (.u64, .u64, .u64)
  | .shrU64 => (.u64, .u64, .u64)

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
  | .andU64, .u64 a, .u64 b => some (.u64 (a &&& b))
  | .orU64, .u64 a, .u64 b => some (.u64 (a ||| b))
  | .xorU64, .u64 a, .u64 b => some (.u64 (a ^^^ b))
  | .shlU64, .u64 a, .u64 b => some (.u64 (a <<< (b &&& 63)))
  | .shrU64, .u64 a, .u64 b => some (.u64 (a >>> (b &&& 63)))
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
  | .andU64 => "&"
  | .orU64 => "|"
  | .xorU64 => "^"
  | .shlU64 => "<<"
  | .shrU64 => ">>"

def CBinOp.isShift : CBinOp → Bool
  | .shlU64 | .shrU64 => true
  | _ => false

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
  | .bin op a b =>
    if op.isShift then s!"({emitExpr ctx a} {op.emit} ({emitExpr ctx b} & 63ULL))"
    else s!"({emitExpr ctx a} {op.emit} {emitExpr ctx b})"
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
  | .bin op a b =>
    if op.isShift then s!"{emitExpr ctx a} {op.emit} ({emitExpr ctx b} & 63ULL)"
    else s!"{emitExpr ctx a} {op.emit} {emitExpr ctx b}"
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

/-- Left-associative boolean conjunction chain, matching Lean's `&&` (`infixl:35`). -/
private def andChain : List CExpr → CExpr
  | [] => .litBool true
  | x :: xs => xs.foldl (.bin .andB) x

section Token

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

def burnBaseParams : List (String × CType) :=
  [ ("signer", .bool), ("acct_writable", .bool), ("mint_writable", .bool),
    ("acct_len", .u64), ("mint_len", .u64), ("auth_len", .u64),
    ("am0", .u64), ("am1", .u64), ("am2", .u64), ("am3", .u64),
    ("ao0", .u64), ("ao1", .u64), ("ao2", .u64), ("ao3", .u64),
    ("have", .u64), ("del0", .u64),
    ("del_tag", .u8), ("state", .u8), ("native", .u8),
    ("mk0", .u64), ("mk1", .u64), ("mk2", .u64), ("mk3", .u64),
    ("supply", .u64), ("mint_init", .u8),
    ("ak0", .u64), ("ak1", .u64), ("ak2", .u64), ("ak3", .u64),
    ("tag", .u8), ("ix_len", .u64), ("amount", .u64) ]

def burnCheckedExtraParams : List (String × CType) :=
  [ ("mint_decimals", .u8), ("decimals", .u8) ]

def burnableExpr : CExpr :=
  andChain
    [ .var 0, .var 1, .var 2,
      .bin .eqU64 (.var 3) (.litU64 165),
      .bin .eqU64 (.var 4) (.litU64 82),
      .bin .neU64 (.var 5) (.litU64 355),
      .bin .leU64 (.var 5) (.litU64 10485760),
      .bin .eqU8 (.var 17) (.litU8 1),
      .bin .neU8 (.var 18) (.litU8 1),
      .bin .eqU8 (.var 24) (.litU8 1),
      .bin .leU64 (.var 31) (.var 14),
      .bin .leU64 (.var 31) (.var 23),
      .bin .eqU64 (.var 6) (.var 19),
      .bin .eqU64 (.var 7) (.var 20),
      .bin .eqU64 (.var 8) (.var 21),
      .bin .eqU64 (.var 9) (.var 22),
      .bin .eqU64 (.var 10) (.var 25),
      .bin .eqU64 (.var 11) (.var 26),
      .bin .eqU64 (.var 12) (.var 27),
      .bin .eqU64 (.var 13) (.var 28),
      .bin .neU64 (.var 10) (.litU64 0),
      .bin .neU64 (.var 10) (.litU64 TokenKernel.incineratorWord),
      .bin .orB (.bin .neU8 (.var 16) (.litU8 1)) (.bin .neU64 (.var 15) (.var 25)) ]

def burnCostExpr (checked : Bool) : CExpr :=
  .bin .addU64
    (.mux (.bin .eqU64 (.var 31) (.litU64 0))
      (.litU64 (if checked then 160 else 149))
      (.litU64 (if checked then 138 else 131)))
    (.mux (.bin .eqU8 (.var 16) (.litU8 1)) (.litU64 2) (.litU64 0))

def burnFn : CFn where
  name := "trjitt_token_burn_cost"
  params := burnBaseParams
  retTy := .u64
  body :=
    .ite
      (andChain
        [ burnableExpr,
          .bin .eqU8 (.var 29) (.litU8 8),
          .bin .leU64 (.litU64 9) (.var 30),
          .bin .leU64 (.var 30) (.litU64 10485760) ])
      (.ret (burnCostExpr false))
      (.ret (.litU64 0))

def burnCheckedFn : CFn where
  name := "trjitt_token_burn_checked_cost"
  params := burnBaseParams ++ burnCheckedExtraParams
  retTy := .u64
  body :=
    .ite
      (andChain
        [ burnableExpr,
          .bin .eqU8 (.var 29) (.litU8 15),
          .bin .leU64 (.litU64 10) (.var 30),
          .bin .leU64 (.var 30) (.litU64 10485760),
          .bin .eqU8 (.var 33) (.var 32) ])
      (.ret (burnCostExpr true))
      (.ret (.litU64 0))

def mintToBaseParams : List (String × CType) :=
  [ ("signer", .bool), ("mint_writable", .bool), ("dst_writable", .bool),
    ("mint_len", .u64), ("dst_len", .u64), ("auth_len", .u64),
    ("mk0", .u64), ("mk1", .u64), ("mk2", .u64), ("mk3", .u64),
    ("ma_tag", .u8),
    ("ma0", .u64), ("ma1", .u64), ("ma2", .u64), ("ma3", .u64),
    ("supply", .u64), ("mint_init", .u8),
    ("dm0", .u64), ("dm1", .u64), ("dm2", .u64), ("dm3", .u64),
    ("dst_state", .u8), ("dst_native", .u8),
    ("ak0", .u64), ("ak1", .u64), ("ak2", .u64), ("ak3", .u64),
    ("tag", .u8), ("ix_len", .u64), ("amount", .u64) ]

def mintToCheckedExtraParams : List (String × CType) :=
  [ ("mint_decimals", .u8), ("decimals", .u8) ]

def mintableExpr : CExpr :=
  andChain
    [ .var 0, .var 1, .var 2,
      .bin .eqU64 (.var 3) (.litU64 82),
      .bin .eqU64 (.var 4) (.litU64 165),
      .bin .neU64 (.var 5) (.litU64 355),
      .bin .leU64 (.var 5) (.litU64 10485760),
      .bin .eqU8 (.var 16) (.litU8 1),
      .bin .eqU8 (.var 10) (.litU8 1),
      .bin .eqU8 (.var 21) (.litU8 1),
      .bin .neU8 (.var 22) (.litU8 1),
      .bin .leU64 (.var 15) (.bin .subU64 (.litU64 18446744073709551615) (.var 29)),
      .bin .eqU64 (.var 17) (.var 6),
      .bin .eqU64 (.var 18) (.var 7),
      .bin .eqU64 (.var 19) (.var 8),
      .bin .eqU64 (.var 20) (.var 9),
      .bin .eqU64 (.var 11) (.var 23),
      .bin .eqU64 (.var 12) (.var 24),
      .bin .eqU64 (.var 13) (.var 25),
      .bin .eqU64 (.var 14) (.var 26) ]

def mintToCostExpr (checked : Bool) : CExpr :=
  .mux (.bin .eqU64 (.var 29) (.litU64 0))
    (.litU64 (if checked then 163 else 132))
    (.litU64 (if checked then 153 else 120))

def mintToFn : CFn where
  name := "trjitt_token_mint_to_cost"
  params := mintToBaseParams
  retTy := .u64
  body :=
    .ite
      (andChain
        [ mintableExpr,
          .bin .eqU8 (.var 27) (.litU8 7),
          .bin .leU64 (.litU64 9) (.var 28),
          .bin .leU64 (.var 28) (.litU64 10485760) ])
      (.ret (mintToCostExpr false))
      (.ret (.litU64 0))

def mintToCheckedFn : CFn where
  name := "trjitt_token_mint_to_checked_cost"
  params := mintToBaseParams ++ mintToCheckedExtraParams
  retTy := .u64
  body :=
    .ite
      (andChain
        [ mintableExpr,
          .bin .eqU8 (.var 27) (.litU8 14),
          .bin .leU64 (.litU64 10) (.var 28),
          .bin .leU64 (.var 28) (.litU64 10485760),
          .bin .eqU8 (.var 31) (.var 30) ])
      (.ret (mintToCostExpr true))
      (.ret (.litU64 0))

def tokenHeader : CHeader where
  guard := "TRJITT_TOKEN_KERNEL_H"
  about := "/* Written by scripts/kernel_c.py from Trjitt/Decompile/CKernel.lean. Do not edit.\n * Transfer and TransferChecked are bytecode-certified in Trjitt/Decompile/VerifiedTokenFastPath.lean; Burn/BurnChecked/MintTo/MintToChecked are AST-proved equal to Trjitt/Decompile/TokenKernel.lean. */"
  fns := [transferFn, transferCheckedFn, burnFn, burnCheckedFn, mintToFn, mintToCheckedFn]

theorem tokenHeader_wf : tokenHeader.wf = true := rfl

theorem burnFn_sound
    (signer acctWritable mintWritable : Bool) (acctLen mintLen authLen : UInt64)
    (am0 am1 am2 am3 ao0 ao1 ao2 ao3 have_ del0 : UInt64) (delTag state native : UInt8)
    (mk0 mk1 mk2 mk3 supply : UInt64) (mintInit : UInt8)
    (ak0 ak1 ak2 ak3 : UInt64) (tag : UInt8) (ixLen amount : UInt64) :
    burnFn.eval []
      [ .bool signer, .bool acctWritable, .bool mintWritable,
        .u64 acctLen, .u64 mintLen, .u64 authLen,
        .u64 am0, .u64 am1, .u64 am2, .u64 am3,
        .u64 ao0, .u64 ao1, .u64 ao2, .u64 ao3,
        .u64 have_, .u64 del0, .u8 delTag, .u8 state, .u8 native,
        .u64 mk0, .u64 mk1, .u64 mk2, .u64 mk3,
        .u64 supply, .u8 mintInit,
        .u64 ak0, .u64 ak1, .u64 ak2, .u64 ak3,
        .u8 tag, .u64 ixLen, .u64 amount ] =
    some (.u64 (TokenKernel.burn signer acctWritable mintWritable acctLen mintLen authLen
      am0 am1 am2 am3 ao0 ao1 ao2 ao3 have_ del0 delTag state native
      mk0 mk1 mk2 mk3 supply mintInit ak0 ak1 ak2 ak3 tag ixLen amount)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold TokenKernel.burn TokenKernel.burnable TokenKernel.burnCost
    dsimp only [burnFn, burnableExpr, burnCostExpr, andChain, List.foldl, lookupVar, evalStmt,
      evalExpr, evalBin, Option.map]
    cases (amount == 0) <;> cases (delTag == 1) <;>
      (dsimp only [CVal.ty]; split <;> rfl)
  · rfl

theorem burnCheckedFn_sound
    (signer acctWritable mintWritable : Bool) (acctLen mintLen authLen : UInt64)
    (am0 am1 am2 am3 ao0 ao1 ao2 ao3 have_ del0 : UInt64) (delTag state native : UInt8)
    (mk0 mk1 mk2 mk3 supply : UInt64) (mintInit : UInt8)
    (ak0 ak1 ak2 ak3 : UInt64) (tag : UInt8) (ixLen amount : UInt64)
    (mintDecimals decimals : UInt8) :
    burnCheckedFn.eval []
      [ .bool signer, .bool acctWritable, .bool mintWritable,
        .u64 acctLen, .u64 mintLen, .u64 authLen,
        .u64 am0, .u64 am1, .u64 am2, .u64 am3,
        .u64 ao0, .u64 ao1, .u64 ao2, .u64 ao3,
        .u64 have_, .u64 del0, .u8 delTag, .u8 state, .u8 native,
        .u64 mk0, .u64 mk1, .u64 mk2, .u64 mk3,
        .u64 supply, .u8 mintInit,
        .u64 ak0, .u64 ak1, .u64 ak2, .u64 ak3,
        .u8 tag, .u64 ixLen, .u64 amount,
        .u8 mintDecimals, .u8 decimals ] =
    some (.u64 (TokenKernel.burnChecked signer acctWritable mintWritable acctLen mintLen authLen
      am0 am1 am2 am3 ao0 ao1 ao2 ao3 have_ del0 delTag state native
      mk0 mk1 mk2 mk3 supply mintInit ak0 ak1 ak2 ak3 tag ixLen amount
      mintDecimals decimals)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold TokenKernel.burnChecked TokenKernel.burnable TokenKernel.burnCost
    dsimp only [burnCheckedFn, burnableExpr, burnCostExpr, andChain, List.foldl, lookupVar, evalStmt,
      evalExpr, evalBin, Option.map]
    cases (amount == 0) <;> cases (delTag == 1) <;>
      (dsimp only [CVal.ty]; split <;> rfl)
  · rfl

theorem mintToFn_sound
    (signer mintWritable dstWritable : Bool) (mintLen dstLen authLen : UInt64)
    (mk0 mk1 mk2 mk3 : UInt64) (maTag : UInt8) (ma0 ma1 ma2 ma3 supply : UInt64) (mintInit : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState dstNative : UInt8)
    (ak0 ak1 ak2 ak3 : UInt64) (tag : UInt8) (ixLen amount : UInt64) :
    mintToFn.eval []
      [ .bool signer, .bool mintWritable, .bool dstWritable,
        .u64 mintLen, .u64 dstLen, .u64 authLen,
        .u64 mk0, .u64 mk1, .u64 mk2, .u64 mk3, .u8 maTag,
        .u64 ma0, .u64 ma1, .u64 ma2, .u64 ma3,
        .u64 supply, .u8 mintInit,
        .u64 dm0, .u64 dm1, .u64 dm2, .u64 dm3, .u8 dstState, .u8 dstNative,
        .u64 ak0, .u64 ak1, .u64 ak2, .u64 ak3,
        .u8 tag, .u64 ixLen, .u64 amount ] =
    some (.u64 (TokenKernel.mintTo signer mintWritable dstWritable mintLen dstLen authLen
      mk0 mk1 mk2 mk3 maTag ma0 ma1 ma2 ma3 supply mintInit
      dm0 dm1 dm2 dm3 dstState dstNative ak0 ak1 ak2 ak3 tag ixLen amount)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold TokenKernel.mintTo TokenKernel.mintable TokenKernel.mintToCost
    dsimp only [mintToFn, mintableExpr, mintToCostExpr, andChain, List.foldl, lookupVar, evalStmt,
      evalExpr, evalBin, Option.map]
    cases (amount == 0) <;> (dsimp only [CVal.ty]; split <;> rfl)
  · rfl

theorem mintToCheckedFn_sound
    (signer mintWritable dstWritable : Bool) (mintLen dstLen authLen : UInt64)
    (mk0 mk1 mk2 mk3 : UInt64) (maTag : UInt8) (ma0 ma1 ma2 ma3 supply : UInt64) (mintInit : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState dstNative : UInt8)
    (ak0 ak1 ak2 ak3 : UInt64) (tag : UInt8) (ixLen amount : UInt64)
    (mintDecimals decimals : UInt8) :
    mintToCheckedFn.eval []
      [ .bool signer, .bool mintWritable, .bool dstWritable,
        .u64 mintLen, .u64 dstLen, .u64 authLen,
        .u64 mk0, .u64 mk1, .u64 mk2, .u64 mk3, .u8 maTag,
        .u64 ma0, .u64 ma1, .u64 ma2, .u64 ma3,
        .u64 supply, .u8 mintInit,
        .u64 dm0, .u64 dm1, .u64 dm2, .u64 dm3, .u8 dstState, .u8 dstNative,
        .u64 ak0, .u64 ak1, .u64 ak2, .u64 ak3,
        .u8 tag, .u64 ixLen, .u64 amount,
        .u8 mintDecimals, .u8 decimals ] =
    some (.u64 (TokenKernel.mintToChecked signer mintWritable dstWritable mintLen dstLen authLen
      mk0 mk1 mk2 mk3 maTag ma0 ma1 ma2 ma3 supply mintInit
      dm0 dm1 dm2 dm3 dstState dstNative ak0 ak1 ak2 ak3 tag ixLen amount
      mintDecimals decimals)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold TokenKernel.mintToChecked TokenKernel.mintable TokenKernel.mintToCost
    dsimp only [mintToCheckedFn, mintableExpr, mintToCostExpr, andChain, List.foldl, lookupVar, evalStmt,
      evalExpr, evalBin, Option.map]
    cases (amount == 0) <;> (dsimp only [CVal.ty]; split <;> rfl)
  · rfl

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

def verOkFn : CFn where
  name := "trjitt_early_ver_ok"
  doc := "/* Tier 0 (O(1)): exact committed version match, or uncommitted overlay content witness when seen_ver == UINT64_MAX - 1. */"
  params := [("seen_ver", .u64), ("ver", .u64), ("ov_eq", .bool)]
  retTy := .bool
  body :=
    .ite (.bin .eqU64 (.var 0) (.litU64 EarlyKernel.overlay_))
      (.ret (.var 2))
      (.ret (.bin .eqU64 (.var 0) (.var 1)))

def roomOkFn : CFn where
  name := "trjitt_early_room_ok"
  doc := "/* Tier 2: generalized `[lo, hi]` room test of lamports or of any u64 in account.data (see trjitt_early_window_mask). */"
  params := [("lo", .u64), ("hi", .u64), ("cur", .u64)]
  retTy := .bool
  body :=
    .ret (.bin .andB (.bin .leU64 (.var 0) (.var 2)) (.bin .leU64 (.var 2) (.var 1)))

def leastEndFn : CFn where
  name := "trjitt_early_least_end"
  doc := "/* Close a balance room's lower bound against u64 underflow for net debit `seen -> post`. */"
  params := [("lo", .u64), ("seen", .u64), ("post", .u64)]
  retTy := .u64
  body :=
    .ret (.call "trjitt_early_least" [.var 0, .var 1, .var 2, .litU64 0])

def mostEndFn : CFn where
  name := "trjitt_early_most_end"
  doc := "/* Close a balance room's upper bound against u64 overflow for net credit `seen -> post`. */"
  params := [("hi", .u64), ("seen", .u64), ("post", .u64)]
  retTy := .u64
  body :=
    .ite (.bin .ltU64 (.var 1) (.var 2))
      (.ret (.call "trjitt_early_most"
        [.var 0, .var 1, .var 1, .bin .subU64 (.litU64 0) (.bin .subU64 (.var 2) (.var 1))]))
      (.ret (.var 0))

def unreadDataOkFn : CFn where
  name := "trjitt_early_unread_data_ok"
  doc := "/* Tier 1 (unread data write-lock severing): header matches, account.data was never read, and cur_lam lies in `[lam_lo, lam_hi]`. */"
  params := [("hdr_same", .bool), ("data_read_touched", .bool), ("lam_lo", .u64), ("lam_hi", .u64), ("cur_lam", .u64)]
  retTy := .bool
  body :=
    .ret (andChain
      [ .var 0,
        .notB (.var 1),
        .bin .leU64 (.var 2) (.var 4),
        .bin .leU64 (.var 4) (.var 3) ])

def chunkIdxFn : CFn where
  name := "trjitt_early_chunk_idx"
  doc := "/* Clamped chunk index `0..63` of byte offset `off` at power-of-two chunk shift `shift` (`2^(shift & 63)` bytes per chunk). */"
  params := [("off", .u64), ("shift", .u64)]
  retTy := .u64
  body :=
    .let_ "q" .u64 (.bin .shrU64 (.var 0) (.var 1))
      (.ite (.bin .ltU64 (.var 2) (.litU64 63))
        (.ret (.var 2))
        (.ret (.litU64 63)))

def chunkBitFn : CFn where
  name := "trjitt_early_chunk_bit"
  doc := "/* Single-bit 64-bit chunk mask `1ULL << trjitt_early_chunk_idx(off, shift)`. */"
  params := [("off", .u64), ("shift", .u64)]
  retTy := .u64
  body :=
    .ret (.bin .shlU64 (.litU64 1) (.call "trjitt_early_chunk_idx" [.var 0, .var 1]))

def chunkMarkFn : CFn where
  name := "trjitt_early_chunk_mark"
  doc := "/* Record byte offset `off` (at chunk shift `shift`) into a 64-bit chunk mask. */"
  params := [("mask", .u64), ("off", .u64), ("shift", .u64)]
  retTy := .u64
  body :=
    .ret (.bin .orU64 (.var 0) (.call "trjitt_early_chunk_bit" [.var 1, .var 2]))

def chunksOkFn : CFn where
  name := "trjitt_early_chunks_ok"
  doc := "/* Tier 3 (64-bit chunk read/dirty mask): header matches, cur_lam lies in `[lam_lo, lam_hi]`, and `(read_chunks & dirty_chunks_since) == 0`. */"
  params :=
    [ ("hdr_same", .bool), ("lam_lo", .u64), ("lam_hi", .u64), ("cur_lam", .u64),
      ("read_chunks", .u64), ("dirty_chunks_since", .u64) ]
  retTy := .bool
  body :=
    .ret (andChain
      [ .var 0,
        .bin .leU64 (.var 1) (.var 3),
        .bin .leU64 (.var 3) (.var 2),
        .bin .eqU64 (.bin .andU64 (.var 4) (.var 5)) (.litU64 0) ])

def chunkMergeOkFn : CFn where
  name := "trjitt_early_chunk_merge_ok"
  doc := "/* Whole-chunk selective merge safety: every chunk in `written_chunks` outside `full_written_chunks` is disjoint from `dirty_chunks_since`. */"
  params := [("written_chunks", .u64), ("full_written_chunks", .u64), ("dirty_chunks_since", .u64)]
  retTy := .bool
  body :=
    .ret (.bin .eqU64
      (.bin .andU64
        (.bin .xorU64 (.var 0) (.bin .andU64 (.var 0) (.var 1)))
        (.var 2))
      (.litU64 0))

def chunkSelectFn : CFn where
  name := "trjitt_early_chunk_select"
  doc := "/* Selective 64-bit word merge by `written_chunks`: `post_word` when `(written_chunks & chunk_mask) != 0`, else `cur_word`. */"
  params := [("written_chunks", .u64), ("chunk_mask", .u64), ("post_word", .u64), ("cur_word", .u64)]
  retTy := .u64
  body :=
    .ite (.bin .neU64 (.bin .andU64 (.var 0) (.var 1)) (.litU64 0))
      (.ret (.var 2))
      (.ret (.var 3))

def windowMaskFn : CFn where
  name := "trjitt_early_window_mask"
  doc := "/* A word of account.data with a room of its own (mint supply at byte 36, token amount at byte 64, any fee counter) is left out when the\n * rest of the account is compared. The bytes of 64-bit word `i` that lie in `[off, off + 8)`; `off` need not be aligned. With several such\n * words the masks are or-ed. */"
  params := [("off", .u64), ("i", .u64)]
  retTy := .u64
  body :=
    .let_ "w" .u64 (.bin .shrU64 (.var 0) (.litU64 3))
      (.let_ "s" .u64 (.bin .shlU64 (.bin .andU64 (.var 0) (.litU64 7)) (.litU64 3))
        (.ite (.bin .eqU64 (.var 1) (.var 2))
          (.ret (.bin .shlU64 (.litU64 18446744073709551615) (.var 3)))
          (.ite (.bin .eqU64 (.var 3) (.litU64 0))
            (.ret (.litU64 0))
            (.ite (.bin .eqU64 (.var 1) (.bin .addU64 (.var 2) (.litU64 1)))
              (.ret (.bin .shrU64 (.litU64 18446744073709551615) (.bin .subU64 (.litU64 64) (.var 3))))
              (.ret (.litU64 0))))))

/-- What differs between word `i` of tables 0 and 1 outside of table 2. -/
def wordRestExpr : CExpr :=
  let x := .bin .xorU64 (.loadWord (.var 0) (.var 4)) (.loadWord (.var 1) (.var 4))
  .bin .xorU64 x (.bin .andU64 x (.loadWord (.var 2) (.var 4)))

def differRestFn : CFn where
  name := "trjitt_early_differ_rest"
  doc := "/* The first word from i on, and below n, at which two copies of account.data differ outside of `mask`, or UINT64_MAX. The words left out are\n * then asked about one by one with trjitt_early_room_ok, and stored with trjitt_early_balance. */"
  params := [("a", .table), ("b", .table), ("mask", .table), ("n", .u64), ("i", .u64)]
  retTy := .u64
  body :=
    .ite (.bin .ltU64 (.var 4) (.var 3))
      (.ite (.bin .eqU64 wordRestExpr (.litU64 0))
        (.again [.var 0, .var 1, .var 2, .var 3, .bin .addU64 (.var 4) (.litU64 1)])
        (.ret (.var 4)))
      (.ret (.litU64 18446744073709551615))

def accountTierFn : CFn where
  name := "trjitt_early_account_tier"
  doc := "/* Unified multi-tier per-account validation decision:\n *   1 = Tier 0 (O(1) version or overlay match),\n *   2 = Tier 1 (unread account.data write-lock severing + `[lam_lo, lam_hi]` balance room),\n *   3 = Tier 3 (`(read_chunks & dirty_chunks_since) == 0` 64-bit chunk mask + `[lam_lo, lam_hi]` balance room),\n *   0 = Stale (re-run required). */"
  params :=
    [ ("seen_ver", .u64), ("ver", .u64),
      ("ov_eq", .bool), ("hdr_same", .bool), ("data_read_touched", .bool),
      ("lam_lo", .u64), ("lam_hi", .u64), ("cur_lam", .u64),
      ("read_chunks", .u64), ("dirty_chunks_since", .u64) ]
  retTy := .u8
  body :=
    .ite (.call "trjitt_early_ver_ok" [.var 0, .var 1, .var 2])
      (.ret (.litU8 1))
      (.ite (.call "trjitt_early_unread_data_ok" [.var 3, .var 4, .var 5, .var 6, .var 7])
        (.ret (.litU8 2))
        (.ite (.call "trjitt_early_chunks_ok" [.var 3, .var 5, .var 6, .var 7, .var 8, .var 9])
          (.ret (.litU8 3))
          (.ret (.litU8 0))))

def guardMemoOkFn : CFn where
  name := "trjitt_early_guard_memo_ok"
  doc := "/* Do the guards of schema `want_schema` still hold for an account on which those of `stamped_schema` held at `stamped_ver`? A committed\n * account (`cur_ver` != UINT64_MAX - 1) of that version, or of any other if its owner, flags and length are the same (`same_owner_len`) and\n * none of the chunks that the guards read (`guard_chunks`) is in `dirty_chunks_since`. No byte of the account is read. Schema 0: no guards. */"
  params :=
    [ ("stamped_schema", .u64), ("want_schema", .u64), ("stamped_ver", .u64), ("cur_ver", .u64),
      ("guard_chunks", .u64), ("dirty_chunks_since", .u64), ("same_owner_len", .bool) ]
  retTy := .bool
  body :=
    .ret (andChain
      [ .bin .neU64 (.var 1) (.litU64 0),
        .bin .eqU64 (.var 0) (.var 1),
        .bin .neU64 (.var 3) (.litU64 EarlyKernel.overlay_),
        .bin .orB (.bin .eqU64 (.var 2) (.var 3))
          (.bin .andB (.var 6) (.bin .eqU64 (.bin .andU64 (.var 4) (.var 5)) (.litU64 0))) ])

def earlyHeader : CHeader where
  guard := "TRJITT_EARLY_H"
  about := "/* Written by scripts/kernel_c.py from Trjitt/Decompile/CKernel.lean. Do not edit.\n *\n * A transaction ran before its turn, on copies of its accounts. May its result be taken at the turn?\n *\n *   i = trjitt_early_changed(names of the copies, names now, n);\n *   if (i == UINT64_MAX) store the accounts as the run left them;\n *   else if (i == 0 && trjitt_early_payer(same, least, most, balance now))\n *     store them so, with trjitt_early_balance(start, left, balance now) for the fee payer;\n *   else run the transaction.\n *\n * Multi-tier per-account validation (`trjitt_early_account_tier`, `accountTier_take_sound` in EarlyKernelSound.lean):\n *   - Tier 0 (`trjitt_early_ver_ok`): O(1) version equality or overlay witness (`seen_ver == UINT64_MAX - 1`);\n *   - Tier 1 (`trjitt_early_unread_data_ok`): unread `account.data` write-lock severing + `[lam_lo, lam_hi]` room;\n *   - Tier 2 (`trjitt_early_room_ok`, `trjitt_early_least_end`, `trjitt_early_most_end`, `trjitt_early_balance`):\n *     generalized `[least, most]` overflow/underflow-safe room & shift (`cur + (post - seen)`) of lamports, or of any u64 in\n *     account.data at any byte offset when the rest of the account is the same (`trjitt_early_window_mask`,\n *     `trjitt_early_differ_rest`; `extractDeltaLens_sound` and `differRest_rest` in DeltaLensExtract.lean);\n *   - Tier 3 (`trjitt_early_chunks_ok`, `trjitt_early_chunk_merge_ok`, `trjitt_early_chunk_select`): 64-bit\n *     `(read_chunks & dirty_chunks_since) == 0` disjointness & selective `written_chunks` merge.\n *\n * Guards of an account that held once (`trjitt_early_guard_memo_ok`, `Run.hit_sound` in VersionGuardMemo.lean): they hold until one of the\n * chunks that they read is written, or owner, flags or length change.\n *\n * `all_take` / `first_take`, `all_take_ov` / `first_take_ov`, and `accountTier_take_sound` in\n * Trjitt/Decompile/EarlyKernelSound.lean prove exact equivalence against Trjitt/Decompile/EarlyRun.lean.\n * No allocation, no lock, no state. tests/early_kernel.c holds it against the definitions of EarlyRun.lean. */"
  fns :=
    [ differFn, changedFn, differOvFn, changedOvFn,
      leastFn, mostFn, payerFn, balanceFn,
      verOkFn, roomOkFn, leastEndFn, mostEndFn,
      unreadDataOkFn, chunkIdxFn, chunkBitFn, chunkMarkFn,
      chunksOkFn, chunkMergeOkFn, chunkSelectFn,
      windowMaskFn, differRestFn, accountTierFn,
      guardMemoOkFn ]

theorem earlyHeader_wf : earlyHeader.wf = true := rfl

def earlyBaseCallees : Callees :=
  [ ("trjitt_early_differ", differFn.eval []),
    ("trjitt_early_differ_ov", differOvFn.eval []),
    ("trjitt_early_least", leastFn.eval []),
    ("trjitt_early_most", mostFn.eval []),
    ("trjitt_early_ver_ok", verOkFn.eval []),
    ("trjitt_early_unread_data_ok", unreadDataOkFn.eval []),
    ("trjitt_early_chunk_idx", chunkIdxFn.eval []),
    ("trjitt_early_chunks_ok", chunksOkFn.eval []) ]

def earlyCallees : Callees :=
  ("trjitt_early_chunk_bit", chunkBitFn.eval earlyBaseCallees) :: earlyBaseCallees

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

theorem verOkFn_sound (seenVer ver : UInt64) (ovEq : Bool) :
    verOkFn.eval [] [.u64 seenVer, .u64 ver, .bool ovEq] =
      some (.bool (EarlyKernel.verOk seenVer ver ovEq)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold verOkFn EarlyKernel.verOk
    dsimp only [evalStmt, evalExpr, evalBin, lookupVar, Option.map]
    cases (seenVer == EarlyKernel.overlay_) <;> rfl
  · rfl

theorem roomOkFn_sound (lo hi cur : UInt64) :
    roomOkFn.eval [] [.u64 lo, .u64 hi, .u64 cur] =
      some (.bool (EarlyKernel.roomOk lo hi cur)) := rfl

theorem leastEndFn_sound (lo seen post : UInt64) :
    leastEndFn.eval earlyCallees [.u64 lo, .u64 seen, .u64 post] =
      some (.u64 (EarlyKernel.leastEnd lo seen post)) := by
  apply CFn.eval_of_inl
  · rfl
  · have hcall :
        evalExpr earlyCallees [.u64 lo, .u64 seen, .u64 post]
          (.call "trjitt_early_least" [.var 0, .var 1, .var 2, .litU64 0]) =
        some (.u64 (EarlyKernel.least lo seen post 0)) :=
      leastFn_sound lo seen post 0
    unfold leastEndFn EarlyKernel.leastEnd
    dsimp only [evalStmt]
    rw [hcall]
    rfl
  · rfl

theorem mostEndFn_sound (hi seen post : UInt64) :
    mostEndFn.eval earlyCallees [.u64 hi, .u64 seen, .u64 post] =
      some (.u64 (EarlyKernel.mostEnd hi seen post)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold mostEndFn EarlyKernel.mostEnd
    by_cases h : seen < post
    · have hlt :
          evalExpr earlyCallees [.u64 hi, .u64 seen, .u64 post]
            (.bin .ltU64 (.var 1) (.var 2)) = some (.bool true) := by
        simp [evalExpr, lookupVar, evalBin, h]
      have hcall :
          evalExpr earlyCallees [.u64 hi, .u64 seen, .u64 post]
            (.call "trjitt_early_most"
              [.var 0, .var 1, .var 1, .bin .subU64 (.litU64 0) (.bin .subU64 (.var 2) (.var 1))]) =
          some (.u64 (EarlyKernel.most hi seen seen (0 - (post - seen)))) :=
        mostFn_sound hi seen seen (0 - (post - seen))
      rw [ite_eq_left h]
      dsimp only [evalStmt]
      rw [hlt]
      dsimp only [↓reduceIte, evalStmt]
      rw [hcall]
      rfl
    · have hlt :
          evalExpr earlyCallees [.u64 hi, .u64 seen, .u64 post]
            (.bin .ltU64 (.var 1) (.var 2)) = some (.bool false) := by
        simp [evalExpr, lookupVar, evalBin, h]
      rw [ite_eq_right h]
      dsimp only [evalStmt]
      rw [hlt]
      rfl
  · rfl

theorem unreadDataOkFn_sound (hdrSame dataReadTouched : Bool) (lamLo lamHi curLam : UInt64) :
    unreadDataOkFn.eval [] [.bool hdrSame, .bool dataReadTouched, .u64 lamLo, .u64 lamHi, .u64 curLam] =
      some (.bool (EarlyKernel.unreadDataOk hdrSame dataReadTouched lamLo lamHi curLam)) := rfl

theorem chunkIdxFn_sound (off shift : UInt64) :
    chunkIdxFn.eval [] [.u64 off, .u64 shift] =
      some (.u64 (EarlyKernel.chunkIdx off shift)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold chunkIdxFn EarlyKernel.chunkIdx
    dsimp only [CVal.ty, pushVar, lookupVar, evalStmt, evalExpr, evalBin, Option.map]
    by_cases h : (off >>> (shift &&& 63)) < 63 <;> simp [h]
  · rfl

theorem chunkBitFn_sound (off shift : UInt64) :
    chunkBitFn.eval earlyBaseCallees [.u64 off, .u64 shift] =
      some (.u64 (EarlyKernel.chunkBit off shift)) := by
  apply CFn.eval_of_inl
  · rfl
  · have hcall :
        evalExpr earlyBaseCallees [.u64 off, .u64 shift]
          (.call "trjitt_early_chunk_idx" [.var 0, .var 1]) =
        some (.u64 (EarlyKernel.chunkIdx off shift)) :=
      chunkIdxFn_sound off shift
    unfold chunkBitFn EarlyKernel.chunkBit
    dsimp only [evalStmt]
    change (match evalExpr earlyBaseCallees [.u64 off, .u64 shift] (.litU64 1),
                evalExpr earlyBaseCallees [.u64 off, .u64 shift]
                  (.call "trjitt_early_chunk_idx" [.var 0, .var 1]) with
          | some va, some vb => evalBin .shlU64 va vb
          | _, _ => none).map Sum.inl = _
    rw [hcall]
    rfl
  · rfl

theorem chunkMarkFn_sound (mask off shift : UInt64) :
    chunkMarkFn.eval earlyCallees [.u64 mask, .u64 off, .u64 shift] =
      some (.u64 (EarlyKernel.chunkMark mask off shift)) := by
  apply CFn.eval_of_inl
  · rfl
  · have hcall :
        evalExpr earlyCallees [.u64 mask, .u64 off, .u64 shift]
          (.call "trjitt_early_chunk_bit" [.var 1, .var 2]) =
        some (.u64 (EarlyKernel.chunkBit off shift)) :=
      chunkBitFn_sound off shift
    unfold chunkMarkFn EarlyKernel.chunkMark
    dsimp only [evalStmt]
    change (match evalExpr earlyCallees [.u64 mask, .u64 off, .u64 shift] (.var 0),
                evalExpr earlyCallees [.u64 mask, .u64 off, .u64 shift]
                  (.call "trjitt_early_chunk_bit" [.var 1, .var 2]) with
          | some va, some vb => evalBin .orU64 va vb
          | _, _ => none).map Sum.inl = _
    rw [hcall]
    rfl
  · rfl

theorem chunksOkFn_sound (hdrSame : Bool) (lamLo lamHi curLam readChunks dirtyChunksSince : UInt64) :
    chunksOkFn.eval [] [.bool hdrSame, .u64 lamLo, .u64 lamHi, .u64 curLam, .u64 readChunks, .u64 dirtyChunksSince] =
      some (.bool (EarlyKernel.chunksOk hdrSame lamLo lamHi curLam readChunks dirtyChunksSince)) := rfl

theorem chunkMergeOkFn_sound (writtenChunks fullWrittenChunks dirtyChunksSince : UInt64) :
    chunkMergeOkFn.eval [] [.u64 writtenChunks, .u64 fullWrittenChunks, .u64 dirtyChunksSince] =
      some (.bool (EarlyKernel.chunkMergeOk writtenChunks fullWrittenChunks dirtyChunksSince)) := rfl

theorem chunkSelectFn_sound (writtenChunks chunkMask postWord curWord : UInt64) :
    chunkSelectFn.eval [] [.u64 writtenChunks, .u64 chunkMask, .u64 postWord, .u64 curWord] =
      some (.u64 (EarlyKernel.chunkSelect writtenChunks chunkMask postWord curWord)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold chunkSelectFn EarlyKernel.chunkSelect
    dsimp only [evalStmt, evalExpr, evalBin, lookupVar, Option.map]
    cases ((writtenChunks &&& chunkMask) != 0) <;> rfl
  · rfl

theorem windowMaskFn_sound (off i : UInt64) :
    windowMaskFn.eval [] [.u64 off, .u64 i] = some (.u64 (EarlyKernel.windowMask off i)) := by
  apply CFn.eval_of_inl
  · rfl
  · unfold windowMaskFn EarlyKernel.windowMask
    dsimp only [CVal.ty, pushVar, lookupVar, evalStmt, evalExpr, evalBin, Option.map]
    simp only [show (3 : UInt64) &&& 63 = 3 from rfl, beq_self_eq_true, ↓reduceIte]
    cases (i == off >>> 3) <;> cases ((off &&& 7) <<< 3 == 0) <;> cases (i == off >>> 3 + 1) <;> rfl
  · rfl

theorem differRestFn_run (a b mask : ByteArray) (n : UInt64) :
    ∀ (k : Nat) (i : UInt64) (fuel : Nat), n.toNat - i.toNat = k → k < fuel →
      differRestFn.run [] fuel [.table a, .table b, .table mask, .u64 n, .u64 i] =
        some (.u64 (EarlyKernel.differRest a b mask n i)) := by
  intro k
  induction k with
  | zero =>
    intro i fuel hk hf
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hn : ¬ i < n := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [EarlyKernel.differRest, dite_eq_right hn]
    simp [CFn.run, differRestFn, typesMatch, CVal.ty, lookupVar, evalStmt, evalExpr, evalBin, hn, EarlyKernel.none_]
  | succ k ih =>
    intro i fuel hk hf
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hi : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hs : (i + 1).toNat = i.toNat + 1 := by
      have h1 := UInt64.lt_iff_toNat_lt.mp hi
      have h2 := n.toNat_lt
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
    have hcond : evalExpr [] [.table a, .table b, .table mask, .u64 n, .u64 i] (.bin .eqU64 wordRestExpr (.litU64 0)) =
        some (.bool (EarlyKernel.wordRest (EarlyKernel.word a i) (EarlyKernel.word b i) (EarlyKernel.word mask i) == 0)) := rfl
    have htm : typesMatch (differRestFn.params.map Prod.snd) [.table a, .table b, .table mask, .u64 n, .u64 i] = true := rfl
    have hlt : evalExpr [] [.table a, .table b, .table mask, .u64 n, .u64 i] (.bin .ltU64 (.var 4) (.var 3)) = some (.bool true) := by
      simp [evalExpr, lookupVar, evalBin, hi]
    rw [EarlyKernel.differRest, dite_eq_left hi, CFn.run, htm]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, differRestFn, evalStmt]
    rw [hlt]; simp only [↓reduceIte]
    rw [hcond]
    cases (EarlyKernel.wordRest (EarlyKernel.word a i) (EarlyKernel.word b i) (EarlyKernel.word mask i) == 0) with
    | true =>
      simp only [↓reduceIte, evalExprs, evalExpr, lookupVar, evalBin, Option.map]
      exact ih (i + 1) fuel (by omega) (by omega)
    | false => simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, lookupVar, Option.map, CVal.ty, beq_self_eq_true]

theorem differRestFn_sound (a b mask : ByteArray) (n i : UInt64) :
    differRestFn.eval [] [.table a, .table b, .table mask, .u64 n, .u64 i] =
      some (.u64 (EarlyKernel.differRest a b mask n i)) :=
  differRestFn_run a b mask n (n.toNat - i.toNat) i (UInt64.size + 1) rfl
    (Nat.lt_of_le_of_lt (Nat.sub_le n.toNat i.toNat) (Nat.lt_succ_of_lt n.toNat_lt))

theorem accountTierFn_sound
    (seenVer ver : UInt64) (ovEq hdrSame dataReadTouched : Bool)
    (lamLo lamHi curLam readChunks dirtyChunksSince : UInt64) :
    accountTierFn.eval earlyCallees
      [ .u64 seenVer, .u64 ver,
        .bool ovEq, .bool hdrSame, .bool dataReadTouched,
        .u64 lamLo, .u64 lamHi, .u64 curLam,
        .u64 readChunks, .u64 dirtyChunksSince ] =
      some (.u8 (EarlyKernel.accountTier seenVer ver ovEq hdrSame dataReadTouched
        lamLo lamHi curLam readChunks dirtyChunksSince)) := by
  let env : List CVal :=
    [ .u64 seenVer, .u64 ver,
      .bool ovEq, .bool hdrSame, .bool dataReadTouched,
      .u64 lamLo, .u64 lamHi, .u64 curLam,
      .u64 readChunks, .u64 dirtyChunksSince ]
  apply CFn.eval_of_inl
  · rfl
  · have hc0 :
        evalExpr earlyCallees env (.call "trjitt_early_ver_ok" [.var 0, .var 1, .var 2]) =
        some (.bool (EarlyKernel.verOk seenVer ver ovEq)) :=
      verOkFn_sound seenVer ver ovEq
    have hc1 :
        evalExpr earlyCallees env
          (.call "trjitt_early_unread_data_ok" [.var 3, .var 4, .var 5, .var 6, .var 7]) =
        some (.bool (EarlyKernel.unreadDataOk hdrSame dataReadTouched lamLo lamHi curLam)) :=
      unreadDataOkFn_sound hdrSame dataReadTouched lamLo lamHi curLam
    have hc3 :
        evalExpr earlyCallees env
          (.call "trjitt_early_chunks_ok" [.var 3, .var 5, .var 6, .var 7, .var 8, .var 9]) =
        some (.bool (EarlyKernel.chunksOk hdrSame lamLo lamHi curLam readChunks dirtyChunksSince)) :=
      chunksOkFn_sound hdrSame lamLo lamHi curLam readChunks dirtyChunksSince
    unfold accountTierFn EarlyKernel.accountTier
    change evalStmt earlyCallees env _ = _
    dsimp only [evalStmt]
    rw [hc0]
    cases EarlyKernel.verOk seenVer ver ovEq
    · dsimp only [Bool.false_eq_true, ↓reduceIte, evalStmt]
      rw [hc1]
      cases EarlyKernel.unreadDataOk hdrSame dataReadTouched lamLo lamHi curLam
      · dsimp only [Bool.false_eq_true, ↓reduceIte, evalStmt]
        rw [hc3]
        cases EarlyKernel.chunksOk hdrSame lamLo lamHi curLam readChunks dirtyChunksSince <;> rfl
      · rfl
    · rfl
  · rfl

theorem guardMemoOkFn_sound (stampedSchema wantSchema stampedVer curVer guardChunks dirtyChunksSince : UInt64) (sameOwnerLen : Bool) :
    guardMemoOkFn.eval []
      [ .u64 stampedSchema, .u64 wantSchema, .u64 stampedVer, .u64 curVer,
        .u64 guardChunks, .u64 dirtyChunksSince, .bool sameOwnerLen ] =
      some (.bool (EarlyKernel.guardMemoOk stampedSchema wantSchema stampedVer curVer guardChunks dirtyChunksSince sameOwnerLen)) := rfl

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
#trjitt_verify_axioms burnFn_sound
#trjitt_verify_axioms burnCheckedFn_sound
#trjitt_verify_axioms mintToFn_sound
#trjitt_verify_axioms mintToCheckedFn_sound
#trjitt_verify_axioms earlyHeader_wf
#trjitt_verify_axioms differFn_sound
#trjitt_verify_axioms changedFn_sound
#trjitt_verify_axioms differOvFn_sound
#trjitt_verify_axioms changedOvFn_sound
#trjitt_verify_axioms leastFn_sound
#trjitt_verify_axioms mostFn_sound
#trjitt_verify_axioms payerFn_sound
#trjitt_verify_axioms balanceFn_sound
#trjitt_verify_axioms verOkFn_sound
#trjitt_verify_axioms roomOkFn_sound
#trjitt_verify_axioms leastEndFn_sound
#trjitt_verify_axioms mostEndFn_sound
#trjitt_verify_axioms unreadDataOkFn_sound
#trjitt_verify_axioms chunkIdxFn_sound
#trjitt_verify_axioms chunkBitFn_sound
#trjitt_verify_axioms chunkMarkFn_sound
#trjitt_verify_axioms chunksOkFn_sound
#trjitt_verify_axioms chunkMergeOkFn_sound
#trjitt_verify_axioms chunkSelectFn_sound
#trjitt_verify_axioms windowMaskFn_sound
#trjitt_verify_axioms differRestFn_sound
#trjitt_verify_axioms accountTierFn_sound
#trjitt_verify_axioms guardMemoOkFn_sound

end Trjitt.Decompile.CKernel
