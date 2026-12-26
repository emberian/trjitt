-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.CKernel

/-!
# Translation validation for the standalone kernels

The parser consumes UTF-8 bytes. It resolves identifiers to local slots in declaration
order, rejecting shadowing. The syntax tree retains casts, masks, subscripts, the loop,
temporary declarations and individual assignments. No source function is an input to parsing.

Target assumptions are 8-bit bytes, 64-bit unsigned long long, stdint.h, fresh header
guards and no interfering macros. Tables denote immutable, aligned uint64_t arrays
represented in little-endian order. The length obligation is explicit at entry.
-/

namespace Trjitt.Decompile.CKernel
namespace C99

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev Bytes := List UInt8
def bytes (s : String) : Bytes := s.toByteArray.data.toList

/-! Reassociate concatenations before kernel reduction. These equalities are about
the bytes of the original emitter, including comments and whitespace. -/

private def put (s : String) (z : Bytes) := bytes s ++ z

private theorem put_cat (s t : String) (z : Bytes) :
    put (s ++ t) z = put s (put t z) := by
  simp only [put, bytes, String.toByteArray_append, ByteArray.data_append,
    Array.toList_append, List.append_assoc]

private theorem put_str (s : String) (z : Bytes) : put (toString s) z = put s z := rfl

private def blocks (f : α → String) (sep : String) : List α → Bytes → Bytes
  | [], z => z
  | x :: xs, z => put (f x) (if xs.isEmpty then z else put sep (blocks f sep xs z))

private theorem put_blocks (f : α → String) (sep : String) (l : List α) (z : Bytes) :
    put (sep.intercalate (l.map f)) z = blocks f sep l z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp only [List.map, String.intercalate_singleton]; rfl
    | cons b l =>
      simp only [List.map, String.intercalate_cons_cons, put_cat] at *
      rw [ih]
      rfl

private abbrev Names := Array (String × CType)

private def expBytes (a : Names) : CExpr → Bytes → Bytes
  | .bin op l r, z =>
    put "(" (expBytes a l (put " " (put op.emit (put " "
    (if op.isShift then put "(" (expBytes a r (put " & 63ULL))" z))
      else expBytes a r (put ")" z))))))
  | .notB e, z => put "(!" (expBytes a e (put ")" z))
  | .mux c t f, z =>
    put "(" (expBytes a c (put " ? " (expBytes a t (put " : " (expBytes a f (put ")" z))))))
  | e, z => put (emitExpr a e) z

private theorem put_expr (a : Names) (e : CExpr) (z : Bytes) :
    put (emitExpr a e) z = expBytes a e z := by
  induction e using CExpr.rec (motive_2 := fun _ => True) generalizing z with
  | bin op l r il ir =>
    rw [emitExpr, expBytes]
    cases op.isShift <;> simp only [Bool.false_eq_true, ↓reduceIte, put_cat, put_str, il, ir]
    rfl
  | mux c t f ic it iff' =>
    rw [emitExpr, expBytes]
    simp only [put_cat, put_str, ic, it, iff']
  | notB e ih => rw [emitExpr, expBytes]; simp only [put_cat, put_str, ih]
  | nil | cons => trivial
  | _ => rfl

private def bareBytes (a : Names) : CExpr → Bytes → Bytes
  | .bin op l r, z =>
    expBytes a l (put " " (put op.emit (put " "
    (if op.isShift then put "(" (expBytes a r (put " & 63ULL)" z)) else expBytes a r z))))
  | .notB e, z => put "!" (expBytes a e z)
  | .mux c t f, z => expBytes a c (put " ? " (expBytes a t (put " : " (expBytes a f z))))
  | e, z => put (emitBare a e) z

private theorem put_bare (a : Names) (e : CExpr) (z : Bytes) :
    put (emitBare a e) z = bareBytes a e z := by
  cases e with
  | bin op l r =>
    rw [emitBare, bareBytes]
    cases op.isShift <;> simp only [Bool.false_eq_true, ↓reduceIte, put_cat, put_str, put_expr]
    rfl
  | mux | notB => rw [emitBare, bareBytes]; simp only [put_cat, put_str, put_expr]
  | _ => rfl

private def bodyBytes (p : Names) (r : CType) (a : Names) (d : Nat) : CStmt → Bytes → Bytes
  | .ite c t f, z =>
    let space := String.ofList (List.replicate (d * 4) ' ')
    put space (put "if (" (bareBytes a c (put ") {\n" (bodyBytes p r a (d+1) t
      (put space (put "} else {\n" (bodyBytes p r a (d+1) f (put space (put "}\n" z)))))))))
  | s, z => put (emitStmt p r a d s) z

private theorem put_body (p : Names) (r : CType) (a : Names) (d : Nat) (s : CStmt) (z : Bytes) :
    put (emitStmt p r a d s) z = bodyBytes p r a d s z := by
  induction s generalizing d z with
  | ite c t f it iff' =>
    rw [emitStmt, bodyBytes]
    simp only [put_cat, put_str, put_bare, it, iff']
    rfl
  | _ => rfl

private def fnBytes (fn : CFn) (z : Bytes) :=
  let a := fn.params.toArray
  put (if fn.doc.isEmpty then "" else fn.doc ++ "\n")
  (put "static inline " (put fn.retTy.emit (put " " (put fn.name (put "("
  ((if fn.params.isEmpty then put "void" else
    blocks (fun p : String × CType => p.2.emitDecl p.1) ", " fn.params)
  (put ") {\n" ((if fn.body.hasAgain then
    fun t => put "    for (;;) {\n" (bodyBytes a fn.retTy a 2 fn.body (put "    }\n" t))
    else bodyBytes a fn.retTy a 1 fn.body) (put "}" z)))))))))

private theorem put_fn (fn : CFn) (z : Bytes) : put fn.emit z = fnBytes fn z := by
  simp only [CFn.emit, fnBytes, put_cat, put_str]
  cases h : fn.params.isEmpty <;> cases k : fn.body.hasAgain <;>
    simp only [Bool.false_eq_true, ↓reduceIte, put_blocks, put_cat, put_body]

private def allFns : List CFn → Bytes → Bytes
  | [], z => z
  | f :: fs, z => fnBytes f (if fs.isEmpty then z else put "\n\n" (allFns fs z))

private theorem blocks_fns (fs : List CFn) (z : Bytes) :
    blocks CFn.emit "\n\n" fs z = allFns fs z := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [blocks, allFns, put_fn, ih]

private def headerBytes (h : CHeader) :=
  put "/* SPDX-License-Identifier: Apache-2.0 */\n" (put h.about (put "\n#ifndef "
    (put h.guard (put "\n#define " (put h.guard (put "\n\n#include <stdint.h>\n\n"
    (allFns h.fns (bytes "\n\n#endif\n"))))))))

private theorem bytes_emit (h : CHeader) : bytes h.emit = headerBytes h := by
  rw [show bytes h.emit = put h.emit [] by simp [put]]
  simp only [CHeader.emit, put_cat, put_str, put_blocks, blocks_fns, headerBytes]
  simp only [put, List.append_nil]

/-! Lexing. Identifiers are packed base 256, without hashing. Accepted characters
are nonzero ASCII. Maximal munch distinguishes adjacent punctuators. -/

def ident (s : String) := (bytes s).foldl (fun n b => n * 256 + b.toNat) 0

inductive Tok where
  | id (n : Nat)
  | sym (n : Nat)
  | u (n : Nat)
  | ull (n : Nat)
  | eol
  | bad
  deriving BEq, Repr

abbrev Tokens := List Tok

private def digit (c : Nat) := 48 ≤ c && c ≤ 57
private def letter (c : Nat) := (97 ≤ c && c ≤ 122) || c == 95 || (65 ≤ c && c ≤ 90)

private def scanName : Bytes → Nat → Nat × Bytes
  | [], n => (n, [])
  | b :: bs, n =>
    if letter b.toNat || digit b.toNat then scanName bs (n * 256 + b.toNat)
    else (n, b :: bs)

private def scanNum : Bytes → Nat → Tok × Bytes
  | [], _ => (.bad, [])
  | b :: bs, n =>
    if digit b.toNat then scanNum bs (n * 10 + b.toNat - 48)
    else if b.toNat == 85 then
      match bs with
      | x :: y :: ys =>
        if x.toNat == 76 && y.toNat == 76 && n < 2^64 then (.ull n, ys)
        else (.u n, bs)
      | _ => (.u n, bs)
    else (.bad, [])

private def afterComment : Bytes → Bool → Option Bytes
  | [], _ => none
  | b :: bs, star =>
    if star && b.toNat == 47 then some bs else afterComment bs (b.toNat == 42)

private def pairPunct (a b : Nat) :=
  (a == b && (a == 38 || a == 124 || a == 60 || a == 62 || a == 43 || a == 45)) ||
  (b == 61 && (a == 33 || a == 61 || a == 60 || a == 62 || a == 43 || a == 45 ||
    a == 42 || a == 47 || a == 37 || a == 38 || a == 94 || a == 124)) ||
  (a == 45 && b == 62)

private def scan : Nat → Bool → Bytes → Tokens
  | 0, _, _ => [.bad]
  | _+1, _, [] => []
  | k+1, directive, b :: bs =>
    let c := b.toNat
    if c == 10 then
      if directive then .eol :: scan k false bs else scan k false bs
    else if c == 32 || c == 9 || c == 13 then scan k directive bs
    else if c == 35 then .sym c :: scan k true bs
    else if letter c then
      let (n, rest) := scanName bs c
      .id n :: scan k directive rest
    else if digit c then
      if c == 48 && (bs.head?.any fun d => digit d.toNat) then [.bad]
      else
        let (t, rest) := scanNum bs (c - 48)
        t :: scan k directive rest
    else match bs with
      | [] => [.sym c]
      | d :: ds =>
        if c == 47 && d.toNat == 42 then
          match afterComment ds false with
          | none => [.bad]
          | some rest => scan k directive rest
        else if pairPunct c d.toNat then .sym (c*256 + d.toNat) :: scan k directive ds
        else .sym c :: scan k directive bs

def lexC99 (s : String) := scan 32768 false (bytes s)

inductive Op where
  | mul | div | mod | add | sub | shl | shr | lt | le | gt | ge | eq | ne
  | band | xor | bor | land | lor | asgn
  deriving DecidableEq, Repr

inductive Expr where
  | slot (i : Nat)
  | u (n : Nat)
  | ull (n : Nat)
  | cast (ty : CType) (x : Expr)
  | neg (x : Expr)
  | compl (x : Expr)
  | bin (op : Op) (x y : Expr)
  | cond (c t f : Expr)
  | index (table idx : Expr)
  | call (name : Nat) (args : Expr)
  | nil
  | cons (head tail : Expr)
  deriving DecidableEq, Repr

inductive Stmt where
  | ret (e : Expr)
  | decl (t : CType) (rhs : Expr) (body : Stmt)
  | branch (c : Expr) (t f : Stmt)
  | store (i : Nat) (rhs : Expr) (body : Stmt)
  | next
  deriving DecidableEq, Repr

end C99

open C99

structure C99Fn where
  name : Nat
  params : List (Nat × CType)
  ret : CType
  loop : Bool
  body : C99.Stmt
  deriving DecidableEq, Repr

namespace C99

private def sym (s : String) := Tok.sym (ident s)
private def kw (s : String) := Tok.id (ident s)


private def eat (t : Tok) : Tokens → Option Tokens
  | x :: xs => if t == x then some xs else none
  | [] => none

private def takeName : Tokens → Option (Nat × Tokens)
  | .id n :: ts => some (n, ts)
  | _ => none

private def parseTy (ts : Tokens) : Option (CType × Tokens) := do
  let .id n :: ts := ts | none
  if n == ident "uint8_t" then return (.u8, ts)
  guard (n == ident "uint64_t")
  if let some more := eat (kw "const") ts then
    return (.table, ← eat (sym "*") more)
  return (.u64, ts)

private def infixOp (n : Nat) : Option (Nat × Op) :=
  if n == ident "*" then some (12, .mul)
  else if n == ident "/" then some (12, .div)
  else if n == ident "%" then some (12, .mod)
  else if n == ident "+" then some (11, .add)
  else if n == ident "-" then some (11, .sub)
  else if n == ident "<<" then some (10, .shl)
  else if n == ident ">>" then some (10, .shr)
  else if n == ident "<" then some (9, .lt)
  else if n == ident "<=" then some (9, .le)
  else if n == ident ">" then some (9, .gt)
  else if n == ident ">=" then some (9, .ge)
  else if n == ident "==" then some (8, .eq)
  else if n == ident "!=" then some (8, .ne)
  else if n == ident "&" then some (7, .band)
  else if n == ident "^" then some (6, .xor)
  else if n == ident "|" then some (5, .bor)
  else if n == ident "&&" then some (4, .land)
  else if n == ident "||" then some (3, .lor)
  else if n == ident "=" then some (1, .asgn)
  else none

/-! A precedence climber. Postfix indexing and direct calls bind above casts.
The right operand of assignment and the third operand of ?: associate to the right.
The recursion limits cause parse failure, never acceptance of a prefix. -/

mutual
private def climb (ctx : List Nat) : Nat → Nat → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | k+1, prec, ts => do
    let (x, ts) ← atom ctx k ts
    moreExpr ctx k prec x ts

private def atom (ctx : List Nat) : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | k+1, ts => do
    let t :: ts := ts | none
    match t with
    | .u n => return (.u n, ts)
    | .ull n => return (.ull n, ts)
    | .id n =>
      if let some tail := eat (sym "(") ts then
        guard (!ctx.contains n)
        if let some rest := eat (sym ")") tail then return (.call n .nil, rest)
        let (args, rest) ← argList ctx k tail
        return (.call n args, rest)
      let some i := ctx.idxOf? n | none
      return (.slot i, ts)
    | .sym n =>
      if n == ident "!" || n == ident "~" then
        let (x, rest) ← climb ctx k 13 ts
        return (if n == ident "!" then .neg x else .compl x, rest)
      guard (n == ident "(")
      if let some (ty, tail) := parseTy ts then
        let (x, rest) ← climb ctx k 13 (← eat (sym ")") tail)
        return (.cast ty x, rest)
      let (x, rest) ← climb ctx k 1 ts
      return (x, ← eat (sym ")") rest)
    | .bad | .eol => none

private def moreExpr (ctx : List Nat) : Nat → Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _, _ => none
  | k+1, prec, x, ts => do
    let .sym n :: tail := ts | return (x, ts)
    if n == ident "[" then
      let (i, rest) ← climb ctx k 1 tail
      moreExpr ctx k prec (.index x i) (← eat (sym "]") rest)
    else if n == ident "?" && prec ≤ 2 then
      let (t, rest) ← climb ctx k 1 tail
      let (f, rest) ← climb ctx k 2 (← eat (sym ":") rest)
      moreExpr ctx k prec (.cond x t f) rest
    else
      let some (p, op) := infixOp n | return (x, ts)
      if p < prec then return (x, ts)
      let (y, rest) ← climb ctx k (if p == 1 then p else p+1) tail
      moreExpr ctx k prec (.bin op x y) rest

private def argList (ctx : List Nat) : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | k+1, ts => do
    let (x, rest) ← climb ctx k 1 ts
    if let some more := eat (sym ",") rest then
      let (xs, endTs) ← argList ctx k more
      return (.cons x xs, endTs)
    return (.cons x .nil, ← eat (sym ")") rest)
end

private def parseStmt : Nat → List Nat → Tokens → Option (Stmt × Tokens)
  | 0, _, _ => none
  | k+1, ctx, ts => do
    if let some tail := eat (kw "return") ts then
      let (x, rest) ← climb ctx 256 1 tail
      return (.ret x, ← eat (sym ";") rest)
    if let some tail := eat (kw "continue") ts then
      return (.next, ← eat (sym ";") tail)
    if let some tail := eat (kw "if") ts then
      let (c, rest) ← climb ctx 256 1 (← eat (sym "(") tail)
      let (t, rest) ← parseStmt k ctx (← eat (sym "{") (← eat (sym ")") rest))
      let rest ← eat (kw "else") (← eat (sym "}") rest)
      let (f, rest) ← parseStmt k ctx (← eat (sym "{") rest)
      return (.branch c t f, ← eat (sym "}") rest)
    if let some tail := eat (kw "const") ts then
      let (ty, rest) ← parseTy tail
      let (n, rest) ← takeName rest
      guard (!ctx.contains n)
      let ctx' := ctx ++ [n]
      let (e, rest) ← climb ctx' 256 1 (← eat (sym "=") rest)
      let (body, rest) ← parseStmt k ctx' (← eat (sym ";") rest)
      return (.decl ty e body, rest)
    let (.bin .asgn (.slot i) e, rest) ← climb ctx 256 1 ts | none
    let (body, rest) ← parseStmt k ctx (← eat (sym ";") rest)
    return (.store i e body, rest)

private def paramList : Nat → List Nat → Tokens → Option ((List (Nat × CType)) × Tokens)
  | 0, _, _ => none
  | k+1, seen, ts => do
    let (ty, rest) ← parseTy ts
    let (n, rest) ← takeName rest
    guard (!seen.contains n)
    if let some more := eat (sym ",") rest then
      let (ps, tail) ← paramList k (n :: seen) more
      return ((n, ty) :: ps, tail)
    return ([(n, ty)], ← eat (sym ")") rest)

private def parseFn (ts : Tokens) : Option (C99Fn × Tokens) := do
  let ts ← eat (kw "inline") (← eat (kw "static") ts)
  let (ty, ts) ← parseTy ts
  let (n, ts) ← takeName ts
  let ts ← eat (sym "(") ts
  let (ps, ts) ← match eat (kw "void") ts with
    | some tail => (eat (sym ")") tail).map ([], ·)
    | none => paramList 128 [] ts
  let ts ← eat (sym "{") ts
  let loop := (eat (kw "for") ts).isSome
  let ts ← if loop then
      [kw "for", sym "(", sym ";", sym ";", sym ")", sym "{"].foldlM (fun r t => eat t r) ts
    else some ts
  let (s, ts) ← parseStmt 128 (ps.map Prod.fst) ts
  let ts ← eat (sym "}") ts
  let ts ← if loop then eat (sym "}") ts else some ts
  return (⟨n, ps, ty, loop, s⟩, ts)

private def functions (ending : Tokens) : Nat → Tokens → Option (List C99Fn)
  | 0, _ => none
  | k+1, ts => do
    if ts == ending then return []
    let (f, tail) ← parseFn ts
    return f :: (← functions ending k tail)

/-- Either standalone definitions or the fixed guard and stdint.h wrapper.
Directive line boundaries are significant, including the trailing newline. -/
private def parseBytes (b : Bytes) : Option (List C99Fn) := do
  let ts := scan 32768 false b
  if ts.head? == some (kw "static") then return ← functions [] 128 ts
  let ts ← eat (kw "ifndef") (← eat (sym "#") ts)
  let (g, ts) ← takeName ts
  let ts ← [Tok.eol, sym "#", kw "define", Tok.id g, .eol, sym "#", kw "include", sym "<",
      kw "stdint", sym ".", kw "h", sym ">", .eol].foldlM (fun r t => eat t r) ts
  functions [sym "#", kw "endif", .eol] 128 ts

end C99

def parseC99TranslationUnit (s : String) : Option (List C99Fn) := parseBytes (bytes s)

namespace C99

/-! The ABI uses the same normalized value for a logical bit and its uint8_t
representation (0 or 1). The cast preserves this refinement. A bare U literal in
the accepted fragment is a byte-sized constant. ULL expressions use 64-bit
unsigned arithmetic. No access goes through the native EarlyKernel.word extern. -/

inductive Result (α : Type) where
  | ok (v : α)
  | ub
  | timeout

def Result.bind (r : Result α) (f : α → Result β) : Result β :=
  match r with
  | .ok x => f x
  | .ub => .ub
  | .timeout => .timeout

abbrev Links := List (Nat × (List CVal → Result CVal))

def cast : CType → CVal → Result CVal
  | .u8, .bool b => .ok (.bool b)
  | .u8, .u8 b => .ok (.u8 b)
  | .u8, .u64 n => .ok (.u8 n.toUInt8)
  | .u64, .u64 n => .ok (.u64 n)
  | .u64, .u8 n => .ok (.u64 n.toUInt64)
  | .table, .table t => .ok (.table t)
  | _, _ => .ub

def read (b : ByteArray) (i : UInt64) : Result CVal :=
  if 8 * (i.toNat + 1) ≤ b.size then .ok (.u64 (Sbpf.readU64LE b (8 * i.toNat)))
  else .ub

def arith : Op → CVal → CVal → Result CVal
  | .eq, .u8 a, .u8 b => .ok (.bool (a == b))
  | .ne, .u8 a, .u8 b => .ok (.bool (a != b))
  | .ne, .bool a, .u8 b => .ok (.bool ((if a then (1 : UInt8) else 0) != b))
  | .eq, .u64 a, .u64 b => .ok (.bool (a == b))
  | .ne, .u64 a, .u64 b => .ok (.bool (a != b))
  | .lt, .u64 a, .u64 b => .ok (.bool (decide (a < b)))
  | .le, .u64 a, .u64 b => .ok (.bool (decide (a ≤ b)))
  | .gt, .u64 a, .u64 b => .ok (.bool (decide (a > b)))
  | .ge, .u64 a, .u64 b => .ok (.bool (decide (a ≥ b)))
  | .add, .u64 a, .u64 b => .ok (.u64 (a + b))
  | .sub, .u64 a, .u64 b => .ok (.u64 (a - b))
  | .mul, .u64 a, .u64 b => .ok (.u64 (a * b))
  | .div, .u64 a, .u64 b => if b == 0 then .ub else .ok (.u64 (a / b))
  | .mod, .u64 a, .u64 b => if b == 0 then .ub else .ok (.u64 (a % b))
  | .band, .u64 a, .u64 b => .ok (.u64 (a &&& b))
  | .bor, .u64 a, .u64 b => .ok (.u64 (a ||| b))
  | .xor, .u64 a, .u64 b => .ok (.u64 (a ^^^ b))
  | .shl, .u64 a, .u64 b => if b.toNat < 64 then .ok (.u64 (a <<< b)) else .ub
  | .shr, .u64 a, .u64 b => if b.toNat < 64 then .ok (.u64 (a >>> b)) else .ub
  | _, _, _ => .ub

def truth : CVal → Bool
  | .bool b => b
  | .u8 x => x != 0
  | .u64 x => x != 0
  | .table _ => true

/-- The right operand is a thunk. -/
def binary (op : Op) (x : CVal) (rhs : Unit → Result CVal) : Result CVal :=
  match op with
  | .land => if truth x then (rhs ()).bind fun v => .ok (.bool (truth v)) else .ok (.bool false)
  | .lor => if truth x then .ok (.bool true) else (rhs ()).bind fun v => .ok (.bool (truth v))
  | _ => (rhs ()).bind (arith op x)

mutual
def expr (fs : Links) (vs : List CVal) : Expr → Result CVal
  | .slot i => match lookupVar vs i with
    | some v => .ok v
    | none => .ub
  | .u n => if n ≤ 255 then .ok (.u8 (UInt8.ofNat n)) else .ub
  | .ull n => .ok (.u64 (UInt64.ofNat n))
  | .cast t x => (expr fs vs x).bind (cast t)
  | .neg x => (expr fs vs x).bind fun v => .ok (.bool (!truth v))
  | .compl x => (expr fs vs x).bind fun v => match v with
    | .u64 n => .ok (.u64 (~~~n))
    | _ => .ub
  | .bin op x y => (expr fs vs x).bind fun v => binary op v (fun _ => expr fs vs y)
  | .cond c t f => (expr fs vs c).bind fun v =>
    if truth v then expr fs vs t else expr fs vs f
  | .index t i => (expr fs vs t).bind fun a =>
    (expr fs vs i).bind fun j => match a, j with
      | .table b, .u64 k => read b k
      | _, _ => .ub
  | .call n args => (exprs fs vs args).bind fun xs =>
    match fs.lookup n with
    | some f => f xs
    | none => .ub
  | _ => .ub

def exprs (fs : Links) (vs : List CVal) : Expr → Result (List CVal)
  | .nil => .ok []
  | .cons e es => (expr fs vs e).bind fun v =>
    (exprs fs vs es).bind fun xs => .ok (v :: xs)
  | _ => .ub
end

/-- A store is visible to the very next RHS. Only the parameter slots survive
a continue. Declarations allocate fresh slots, including the emitted temporaries. -/
def step (fs : Links) (arity : Nat) (vs : List CVal) : Stmt → Result (Sum CVal (List CVal))
  | .ret x => (expr fs vs x).bind fun v => .ok (.inl v)
  | .decl t e s => (expr fs vs e).bind fun v =>
    (cast t v).bind fun w => step fs arity (pushVar vs w) s
  | .branch c t f => (expr fs vs c).bind fun v =>
    if truth v then step fs arity vs t else step fs arity vs f
  | .store i e s => (expr fs vs e).bind fun v =>
    if i < arity then step fs arity (vs.set i v) s else .ub
  | .next => .ok (.inr (vs.take arity))

def run (fs : Links) (f : C99Fn) : Nat → List CVal → Result CVal
  | 0, _ => .timeout
  | k+1, vs => (step fs f.params.length vs f.body).bind fun r => match r with
    | .inl v => cast f.ret v
    | .inr ws => if f.loop then run fs f k ws else .ub

end C99

def evalC99 (fs : Links) (f : C99Fn) (vs : List CVal) : Result CVal :=
  C99.run fs f (UInt64.size + 1) vs

namespace C99

/-! Expected target trees. The source spelling of no operator or statement is
consulted. In particular a missing mask, stale temporary or precedence change
causes structural equality on the *parsed* tree to fail. -/

def abi : CType → CType
  | .bool => .u8
  | t => t

def opCode : CBinOp → Op
  | .andB => .land
  | .orB => .lor
  | .eqU8 | .eqU64 => .eq
  | .neU8 | .neU64 => .ne
  | .ltU64 => .lt
  | .leU64 => .le
  | .addU64 => .add
  | .subU64 => .sub
  | .andU64 => .band
  | .orU64 => .bor
  | .xorU64 => .xor
  | .shlU64 => .shl
  | .shrU64 => .shr

def binTree (op : CBinOp) (x y : Expr) : Expr :=
  .bin (opCode op) x (match op with
    | .shlU64 | .shrU64 => .bin .band y (.ull 63)
    | _ => y)

def typed (t : CType) (x : Expr) : Expr :=
  match t with
  | .bool | .u8 => .cast .u8 x
  | _ => x

mutual
def tree (ctx : List CType) : CExpr → Expr
  | .var i => if ctx[i]? == some .bool then .bin .ne (.slot i) (.u 0) else .slot i
  | .litU64 x => .ull x.toNat
  | .litU8 x => .cast .u8 (.u x.toNat)
  | .litBool b => .u (if b then 1 else 0)
  | .notB x => .neg (tree ctx x)
  | .bin op x y => binTree op (tree ctx x) (tree ctx y)
  | .mux c t f => .cond (tree ctx c) (tree ctx t) (tree ctx f)
  | .loadWord t i => .index (tree ctx t) (tree ctx i)
  | .call n xs => .call (ident n) (trees ctx xs)
def trees (ctx : List CType) : List CExpr → Expr
  | [] => .nil
  | x :: xs => .cons (tree ctx x) (trees ctx xs)
end

/-- The loop fragment in these headers has an unchanged prefix and one final
word update. Require every identity argument, including its precise index. -/
def update : Nat → Nat → List CExpr → Option CExpr
  | _, 0, xs => match xs with
    | [x] => some x
    | _ => none
  | j, k+1, xs => match xs with
    | .var i :: tail => if i == j then update (j+1) k tail else none
    | _ => none

def block (r : CType) (ctx : List CType) : CStmt → Stmt
  | .ret e => .ret (typed r (tree ctx e))
  | .let_ _ t e s => .decl (abi t) (typed t (tree ctx e)) (block r (ctx ++ [t]) s)
  | .ite c t f => .branch (tree ctx c) (block r ctx t) (block r ctx f)
  | .again xs =>
    let j := ctx.length - 1
    let e := (update 0 j xs).getD (.var 0)
    .decl .u64 (tree ctx e) (.store j (.slot ctx.length) .next)

def target (f : CFn) : C99Fn where
  name := ident f.name
  params := f.params.map fun p => (ident p.1, abi p.2)
  ret := abi f.retTy
  loop := f.body.hasAgain
  body := block f.retTy (f.params.map Prod.snd) f.body

/-! Refinement types. A count and all the tables of one call share a ghost
word count n. A dominating true test can refine one slot, or literal zero,
to an index below n. All operands, including skipped ones, must check. -/

inductive Kind where
  | plain (t : CType)
  | count
  deriving DecidableEq, Repr

def Kind.ty : Kind → CType
  | .plain t => t
  | .count => .u64

def kinds : List CType → List Kind
  | .table :: ts => .plain .table :: (match ts with
    | .u64 :: more => .count :: more.map Kind.plain
    | _ => kinds ts)
  | ts => ts.map Kind.plain

abbrev Sig := String × List Kind × CType
def signature (f : CFn) : Sig := (f.name, kinds (f.params.map Prod.snd), f.retTy)

inductive Has (n : Nat) : Kind → CVal → Prop where
  | bit (b : Bool) : Has n (.plain .bool) (.bool b)
  | byte (b : UInt8) : Has n (.plain .u8) (.u8 b)
  | word (i : UInt64) : Has n (.plain .u64) (.u64 i)
  | table (b : ByteArray) (h : 8 * n ≤ b.size) : Has n (.plain .table) (.table b)
  | count (i : UInt64) (h : i.toNat = n) : Has n .count (.u64 i)

inductive Fits (n : Nat) : List Kind → List CVal → Prop where
  | nil : Fits n [] []
  | cons : Has n t v → Fits n ts vs → Fits n (t :: ts) (v :: vs)

/-- No extra scalar preconditions. On a table API, the count parameter
immediately following the tables must fit each of them. -/
def Inputs (f : CFn) (args : List CVal) : Prop :=
  ∃ n, Fits n (signature f).2.1 args

inductive Guard where
  | empty
  | zero
  | slot (i : Nat)

def inRange (g : Guard) (idx : CExpr) : Bool :=
  match g, idx with
  | .zero, .litU64 i => i == 0
  | .slot j, .var i => i == j
  | _, _ => false

def refine (ts : List Kind) : CExpr → Guard
  | .bin .ltU64 (.var i) (.var j) => if ts[j]? == some .count then .slot i else .empty
  | .bin .neU64 (.var j) (.litU64 x) =>
    if ts[j]? == some .count && x == 0 then .zero else .empty
  | _ => .empty

mutual
def check (sigs : List Sig) (ts : List Kind) (g : Guard) : CExpr → Option Kind
  | .var i => ts[i]?
  | .litBool _ => none
  | .litU8 _ => some (.plain .u8)
  | .litU64 _ => some (.plain .u64)
  | .notB e => if check sigs ts g e == some (.plain .bool) then some (.plain .bool) else none
  | .bin op x y => (check sigs ts g x).bind fun a => (check sigs ts g y).bind fun b =>
    if a.ty == op.sig.1 && b.ty == op.sig.2.1 then some (.plain op.sig.2.2) else none
  | .mux c x y => (check sigs ts g x).bind fun a =>
    if check sigs ts g c == some (.plain .bool) && check sigs ts g y == some a then
      some a else none
  | .loadWord t i =>
    if check sigs ts g t == some (.plain .table) && check sigs ts g i == some (.plain .u64)
      && inRange g i then some (.plain .u64) else none
  | .call name xs => (sigs.lookup name).bind fun sig =>
    if checks sigs ts g xs == some sig.1 then some (.plain sig.2) else none

def checks (sigs : List Sig) (ts : List Kind) (g : Guard) : List CExpr → Option (List Kind)
  | [] => some []
  | x :: xs => (check sigs ts g x).bind fun a => (checks sigs ts g xs).bind fun b => some (a :: b)
end

def checkBlock (sigs : List Sig) (ps : List Kind) (r : CType) (ts : List Kind) (g : Guard) :
    CStmt → Bool
  | .ret e => check sigs ts g e == some (.plain r)
  | .let_ _ t e s =>
    check sigs ts g e == some (.plain t) &&
    checkBlock sigs ps r (ts ++ [.plain t]) .empty s
  | .ite c t f => check sigs ts g c == some (.plain .bool) &&
    checkBlock sigs ps r ts (refine ts c) t && checkBlock sigs ps r ts .empty f
  | .again xs =>
    ts == ps && ts == ts.dropLast ++ [.plain .u64] &&
      ((update 0 (ts.length - 1) xs).bind (check sigs ts g) == some (.plain .u64))

def safe (sigs : List Sig) (f : CFn) :=
  let ps := (signature f).2.1
  ps.map Kind.ty == f.params.map Prod.snd && checkBlock sigs ps f.retTy ps .empty f.body

end C99

def SafeForC99 (sigs : List Sig) (f : CFn) (p : C99Fn) : Bool :=
  decide (p = target f) && safe sigs f

namespace C99

variable {n : Nat} {t : Kind} {v : CVal} {ts : List Kind} {vs : List CVal}
  {cs : Callees} {fs : Links} {sigs : List Sig} {g : Guard}

theorem Has.ty (h : Has n t v) : v.ty = t.ty := by cases h <;> rfl

theorem Fits.types (h : Fits n ts vs) : typesMatch (ts.map Kind.ty) vs = true := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [typesMatch, h.ty, ih]

theorem Fits.length (h : Fits n ts vs) : vs.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Fits.lookup (h : Fits n ts vs) {i : Nat} (hi : ts[i]? = some t) :
    ∃ w, lookupVar vs i = some w ∧ Has n t w := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hv _ ih =>
    cases i with
    | zero => simp at hi; subst t; exact ⟨_, rfl, hv⟩
    | succ i => exact ih (i := i) (by simpa using hi)

theorem Fits.push (h : Fits n ts vs) (hv : Has n t v) :
    Fits n (ts ++ [t]) (pushVar vs v) := by
  induction h with
  | nil => exact .cons hv .nil
  | cons h _ ih => exact .cons h ih

def Valid (n : Nat) (vs : List CVal) : Guard → Prop
  | .empty => True
  | .zero => 0 < n
  | .slot i => ∃ w : UInt64, lookupVar vs i = some (.u64 w) ∧ w.toNat < n

theorem dominates (h : Fits n ts vs) {c : CExpr}
    (hc : evalExpr cs vs c = some (.bool true)) : Valid n vs (refine ts c) := by
  unfold refine
  split
  · rename_i i j
    split
    · rename_i hj
      obtain ⟨v, hv, ht⟩ := h.lookup (beq_iff_eq.mp hj)
      cases ht with
      | count m hm =>
        simp only [evalExpr, hv] at hc
        cases hi : lookupVar vs i with
        | none => simp [hi] at hc
        | some w =>
          cases w <;> simp [hi, evalBin] at hc
          exact ⟨_, hi, hm ▸ UInt64.lt_iff_toNat_lt.mp hc⟩
    · trivial
  · rename_i j x
    split
    · rename_i hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hj
      obtain ⟨v, hv, ht⟩ := h.lookup hj.1
      cases ht with
      | count m hm =>
        simp [evalExpr, hv, hj.2, evalBin] at hc
        unfold Valid
        have : m.toNat ≠ 0 := fun e => hc (UInt64.toNat_inj.mp e)
        omega
    · trivial
  · trivial

theorem below (h : Valid n vs g) {e : CExpr} {i : UInt64}
    (hg : inRange g e = true) (he : evalExpr cs vs e = some (.u64 i)) : i.toNat < n := by
  unfold inRange at hg
  split at hg
  · simp only [beq_iff_eq] at hg
    simp [evalExpr, hg] at he
    subst i
    exact h
  · simp only [beq_iff_eq] at hg
    obtain ⟨w, hw, hw'⟩ := h
    simp [evalExpr, hg, hw] at he
    exact he ▸ hw'
  · contradiction

/-- Callees must be total and pure on the checked signature, and the target
link must execute the corresponding C function. Discharged below for both headers. -/
def Linked (sigs : List Sig) (cs : Callees) (fs : Links) : Prop :=
  ∀ ⦃name p r⦄, sigs.lookup name = some (p, r) →
    ∀ {n args}, Fits n p args →
      ∃ f g v, cs.lookup name = some f ∧ fs.lookup (ident name) = some g ∧
        f args = some v ∧ g args = .ok v ∧ Has n (.plain r) v

private theorem bool_val {v : CVal} (h : v.ty = .bool) : ∃ b, v = .bool b := by
  cases v <;> simp_all [CVal.ty]

private theorem byte_val {v : CVal} (h : v.ty = .u8) : ∃ b, v = .u8 b := by
  cases v <;> simp_all [CVal.ty]

private theorem word_val {v : CVal} (h : v.ty = .u64) : ∃ b, v = .u64 b := by
  cases v <;> simp_all [CVal.ty]

theorem masked (w : UInt64) : (w &&& 63).toNat < 64 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_succ_of_le (Nat.and_le_right (n := w.toNat) (m := 63))

private theorem bin_ok (op : CBinOp) {x y : Expr} {a b : CVal}
    (hx : expr fs vs x = .ok a) (hy : expr fs vs y = .ok b)
    (ha : a.ty = op.sig.1) (hb : b.ty = op.sig.2.1) :
    ∃ v, evalBin op a b = some v ∧ expr fs vs (binTree op x y) = .ok v ∧
      Has n (.plain op.sig.2.2) v := by
  cases op <;> simp only [CBinOp.sig] at ha hb ⊢
  all_goals
    first
    | obtain ⟨a, rfl⟩ := bool_val ha
      obtain ⟨b, rfl⟩ := bool_val hb
      cases a <;> simp [binTree, opCode, expr, hx, hy, Result.bind, binary, truth, evalBin]
      all_goals constructor
    | obtain ⟨a, rfl⟩ := byte_val ha
      obtain ⟨b, rfl⟩ := byte_val hb
      simp [binTree, opCode, expr, hx, hy, Result.bind, binary, arith, evalBin]
      constructor
    | obtain ⟨a, rfl⟩ := word_val ha
      obtain ⟨b, rfl⟩ := word_val hb
      simp [binTree, opCode, expr, hx, hy, Result.bind, binary, arith, evalBin, -UInt64.toNat_and, masked]
      constructor

def Agrees (cs : Callees) (fs : Links) (ts : List Kind) (vs : List CVal)
    (n : Nat) (e : CExpr) (t : Kind) : Prop :=
  ∃ v, evalExpr cs vs e = some v ∧ expr fs vs (tree (ts.map Kind.ty) e) = .ok v ∧ Has n t v

def ArgsAgree (cs : Callees) (fs : Links) (ts : List Kind) (vs : List CVal)
    (n : Nat) (es : List CExpr) (us : List Kind) : Prop :=
  ∃ ws, evalExprs cs vs es = some ws ∧ exprs fs vs (trees (ts.map Kind.ty) es) = .ok ws ∧
    Fits n us ws

theorem expr_ok (links : Linked sigs cs fs) (env : Fits n ts vs) (hg : Valid n vs g)
    (e : CExpr) : ∀ {k}, check sigs ts g e = some k → Agrees cs fs ts vs n e k := by
  induction e using CExpr.rec
      (motive_2 := fun es => ∀ {us}, checks sigs ts g es = some us → ArgsAgree cs fs ts vs n es us) with
  | var i =>
    intro k h
    rw [check] at h
    obtain ⟨w, hw, ht⟩ := env.lookup h
    refine ⟨w, hw, ?_, ht⟩
    cases ht <;> simp [tree, List.getElem?_map, h, Kind.ty, expr, hw, Result.bind, binary, arith]
    rename_i b
    cases b <;> rfl
  | litBool => simp [check]
  | litU8 b =>
    intro k h
    simp [check] at h
    subst k
    refine ⟨_, rfl, ?_, .byte b⟩
    have hle : b.toNat ≤ 255 := Nat.le_of_lt_succ b.toNat_lt
    simp [tree, expr, hle, Result.bind, cast]
  | litU64 w =>
    intro k h
    simp [check] at h
    subst k
    refine ⟨_, rfl, ?_, .word w⟩
    simp [tree, expr]
  | notB e ih =>
    intro k h
    rw [check] at h
    split at h
    · rename_i he
      obtain ⟨w, hw, hw', ht⟩ := ih (beq_iff_eq.mp he)
      cases ht
      cases h
      exact ⟨_, by rw [evalExpr, hw], by rw [tree, expr, hw']; rfl, .bit _⟩
    · contradiction
  | bin op x y ix iy =>
    intro k h
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, hc⟩ := h
    split at hc
    · rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      cases hc
      obtain ⟨u, hu, hu', tu⟩ := ix ha
      obtain ⟨v, hv, hv', tv⟩ := iy hb
      obtain ⟨w, hw, hw', tw⟩ := bin_ok (n := n) op hu' hv' (tu.ty.trans hs.1) (tv.ty.trans hs.2)
      exact ⟨w, by rw [evalExpr, hu, hv]; exact hw, by rw [tree]; exact hw', tw⟩
    · contradiction
  | mux c x y ic ix iy =>
    intro k h
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hb⟩ := h
    split at hb
    · rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      cases hb
      obtain ⟨b, eb, eb', tb⟩ := ic hs.1
      obtain ⟨u, eu, eu', tu⟩ := ix ha
      obtain ⟨v, ev, ev', tv⟩ := iy hs.2
      cases tb with
      | bit b =>
        cases b
        · exact ⟨v, by simp [evalExpr, eb, eu, ev, tu.ty, tv.ty],
            by simp [tree, expr, eb', Result.bind, truth, ev'], tv⟩
        · exact ⟨u, by simp [evalExpr, eb, eu, ev, tu.ty, tv.ty],
            by simp [tree, expr, eb', Result.bind, truth, eu'], tu⟩
    · contradiction
  | loadWord t i it ii =>
    intro k h
    rw [check] at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      cases h
      obtain ⟨u, eu, eu', tu⟩ := it hs.1.1
      obtain ⟨v, ev, ev', tv⟩ := ii hs.1.2
      cases tu with
      | table b extent =>
        cases tv with
        | word j =>
          have hle := below hg hs.2 ev
          have ok : 8 * (j.toNat + 1) ≤ b.size := by omega
          exact ⟨_, by rw [evalExpr, eu, ev], by
            simp [tree, expr, eu', ev', Result.bind, read, ok, EarlyKernel.word], .word _⟩
    · contradiction
  | call name xs ih =>
    intro k h
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p, r⟩, hp, he⟩ := h
    split at he
    · rename_i hs
      cases he
      obtain ⟨ws, hw, hw', ht⟩ := ih (beq_iff_eq.mp hs)
      obtain ⟨f, l, v, hf, hl, hv, hv', tv⟩ := links hp ht
      exact ⟨v, by simp [evalExpr, hf, hw, hv],
        by simp [tree, expr, hw', Result.bind, hl, hv'], tv⟩
    · contradiction
  | nil =>
    rename_i us h
    simp [checks] at h
    subst us
    exact ⟨[], rfl, rfl, .nil⟩
  | cons x xs ix ixs =>
    rename_i us h
    simp only [checks, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, as, hs, rfl⟩ := h
    obtain ⟨v, hv, hv', tv⟩ := ix ha
    obtain ⟨ws, hw, hw', tw⟩ := ixs hs
    exact ⟨_, by simp only [evalExprs, hv, hw], by simp [trees, exprs, hv', hw', Result.bind],
      .cons tv tw⟩

/-! Sequential loop lowering. First recover the unchanged argument prefix.
Then execute a fresh declaration, one store and a continue in the target. -/

private theorem push_eq (vs : List CVal) (v : CVal) : pushVar vs v = vs ++ [v] := by
  induction vs <;> simp_all [pushVar]

private theorem get_eq (vs : List CVal) (i : Nat) : lookupVar vs i = vs[i]? := by
  induction vs generalizing i <;> cases i <;> simp_all [lookupVar]

private theorem split_word {pre : List Kind} (h : Fits n (pre ++ [.plain .u64]) vs) :
    ∃ ws w, vs = ws ++ [.u64 w] ∧ Fits n pre ws := by
  induction pre generalizing vs with
  | nil =>
    cases h with
    | cons a b => cases a; cases b; exact ⟨[], _, rfl, .nil⟩
  | cons a pre ih =>
    cases h with
    | cons ht hs =>
      obtain ⟨ws, w, rfl, hw⟩ := ih hs
      exact ⟨_ :: ws, w, rfl, .cons ht hw⟩

private theorem prefix_ok (cs : Callees) (vs : List CVal) (ws : List CVal)
    {j : Nat} {xs : List CExpr} {e : CExpr} (h : update j ws.length xs = some e)
    (lookup : ∀ i, i < ws.length → lookupVar vs (j+i) = ws[i]?)
    (he : evalExpr cs vs e = some v) : evalExprs cs vs xs = some (ws ++ [v]) := by
  induction ws generalizing j xs with
  | nil =>
    simp only [List.length_nil] at h
    unfold update at h
    split at h
    · cases h
      simp [evalExprs, he]
    · contradiction
  | cons a ws ih =>
    simp only [List.length_cons] at h
    unfold update at h
    split at h
    · rename_i i tail
      split at h
      · rename_i hij
        simp only [beq_iff_eq] at hij
        subst i
        have head : lookupVar vs j = some a := by simpa using lookup 0 (by simp)
        have rest : ∀ i, i < ws.length → lookupVar vs (j+1+i) = ws[i]? := by
          intro i hi
          rw [show j+1+i = j+(i+1) by omega]
          simpa using lookup (i+1) (by simp [hi])
        simp [evalExprs, evalExpr, head, ih h rest]
      · contradiction
    · contradiction

private theorem execute_store (e : Expr) (ws : List CVal) (old new : UInt64)
    (he : expr fs (ws ++ [.u64 old]) e = .ok (.u64 new)) :
    step fs (ws.length+1) (ws ++ [.u64 old])
      (.decl .u64 e (.store ws.length (.slot (ws.length+1)) .next)) =
      .ok (.inr (ws ++ [.u64 new])) := by
  have get : lookupVar (pushVar (ws ++ [.u64 old]) (.u64 new)) (ws.length+1) =
      some (.u64 new) := by
    rw [push_eq, get_eq, List.getElem?_append_right (by simp)]
    simp
  simp only [step, he, Result.bind, cast, expr, get, Nat.lt_succ_self, ↓reduceIte]
  rw [push_eq, List.append_assoc, List.set_append_right _ _ (Nat.le_refl _)]
  simp [List.take_append, List.take_of_length_le]

private theorem cast_ok {r : CType} (h : Has n (.plain r) v) :
    cast (abi r) v = .ok v := by cases h <;> rfl

private theorem typed_ok {r : CType} {e : Expr} (h : Has n (.plain r) v)
    (he : expr fs vs e = .ok v) : expr fs vs (typed r e) = .ok v := by
  cases h <;> simp [typed, expr, he, Result.bind, cast]

def Exit (n : Nat) (ps : List Kind) (r : CType) (loop : Bool) : Sum CVal (List CVal) → Prop
  | .inl w => Has n (.plain r) w
  | .inr ws => loop = true ∧ Fits n ps ws

theorem block_ok (links : Linked sigs cs fs) {ps : List Kind} {r : CType} {loop : Bool}
    (s : CStmt) (env : Fits n ts vs) (hg : Valid n vs g)
    (lp : s.hasAgain = true → loop = true) (hc : checkBlock sigs ps r ts g s = true) :
    ∃ z, evalStmt cs vs s = some z ∧ step fs ps.length vs (block r (ts.map Kind.ty) s) = .ok z ∧
      Exit n ps r loop z := by
  induction s generalizing ts vs g with
  | ret e =>
    simp only [checkBlock, beq_iff_eq] at hc
    obtain ⟨w, hw, hw', ht⟩ := expr_ok links env hg e hc
    exact ⟨.inl w, by simp [evalStmt, hw],
      by simp [block, step, typed_ok ht hw', Result.bind], ht⟩
  | let_ name t e s ih =>
    simp only [checkBlock, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨w, hw, hw', ht⟩ := expr_ok links env hg e hc.1
    obtain ⟨z, hz, hz', ok⟩ := ih (env.push ht) (g := .empty) trivial lp hc.2
    simp only [List.map_append, List.map, Kind.ty] at hz'
    exact ⟨z, by simp [evalStmt, hw, ht.ty, Kind.ty, hz],
      by simp [block, step, typed_ok ht hw', Result.bind, cast_ok ht, hz'], ok⟩
  | ite c t f it iff' =>
    simp only [checkBlock, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨w, hw, hw', ht⟩ := expr_ok links env hg c hc.1.1
    cases ht with
    | bit b =>
      cases b
      · obtain ⟨z, hz, hz', ok⟩ := iff' env (g := .empty) trivial
          (fun h => lp (by simp [CStmt.hasAgain, h])) hc.2
        exact ⟨z, by simp [evalStmt, hw, hz], by simp [block, step, hw', Result.bind, truth, hz'], ok⟩
      · obtain ⟨z, hz, hz', ok⟩ := it env (dominates env hw)
          (fun h => lp (by simp [CStmt.hasAgain, h])) hc.1.2
        exact ⟨z, by simp [evalStmt, hw, hz], by simp [block, step, hw', Result.bind, truth, hz'], ok⟩
  | again xs =>
    simp only [checkBlock, Bool.and_eq_true, beq_iff_eq, Option.bind_eq_some_iff] at hc
    obtain ⟨⟨rfl, shape⟩, e, he, hc⟩ := hc
    obtain ⟨w, hw, hw', ht⟩ := expr_ok links env hg e hc
    cases ht with
    | word new =>
      obtain ⟨ws, old, rfl, fit⟩ := split_word (shape ▸ env : Fits n (ts.dropLast ++ [.plain .u64]) vs)
      have len : ts.length = ws.length + 1 := by simpa using env.length.symm
      rw [len, Nat.add_sub_cancel] at he
      have evals := prefix_ok cs _ ws he (fun i hi => by
        rw [Nat.zero_add, get_eq, List.getElem?_append_left hi]) hw
      refine ⟨.inr (ws ++ [.u64 new]), by simp [evalStmt, evals], ?_, lp rfl, ?_⟩
      · simp only [block, List.length_map, len, Nat.add_sub_cancel, he, Option.getD_some]
        exact execute_store _ ws old new hw'
      · have f := fit.push (.word new)
        rw [push_eq, ← shape] at f
        exact f

/-- Fuel exhaustion is distinguished from UB. The same fuel on both sides
also gives a refinement theorem for checked loops that might not terminate. -/
def observe : Option CVal → Result CVal
  | none => .timeout
  | some w => .ok w

theorem run_ok (links : Linked sigs cs fs) {f : CFn} (hf : safe sigs f = true)
    (k : Nat) (h : Fits n (signature f).2.1 vs) :
    run fs (target f) k vs = observe (f.run cs k vs) ∧
    (∀ w, f.run cs k vs = some w → Has n (.plain f.retTy) w) := by
  simp only [safe, Bool.and_eq_true, beq_iff_eq] at hf
  induction k generalizing vs with
  | zero => simp [run, CFn.run, observe]
  | succ k ih =>
    obtain ⟨z, hz, hz', ok⟩ := block_ok links f.body h (g := .empty) trivial (fun h => h) hf.2
    rw [hf.1] at hz'
    have hm := h.types
    rw [hf.1] at hm
    have len : (target f).params.length = (signature f).2.1.length := by
      simpa [target] using (congrArg List.length hf.1).symm
    change step fs _ vs (target f).body = _ at hz'
    rw [run, len, hz', CFn.run, hm, hz]
    cases z with
    | inl w =>
      change Has n (.plain f.retTy) w at ok
      simp [Result.bind, target, cast_ok ok, ok.ty, Kind.ty, observe, ok]
    | inr ws =>
      obtain ⟨hl, hs⟩ := ok
      change f.body.hasAgain = true at hl
      have hl' : (target f).loop = true := hl
      simpa only [Result.bind, hl', Bool.not_true, Bool.false_eq_true, ↓reduceIte] using ih hs

end C99

theorem evalC99_refines {sigs : List Sig} {cs : Callees} {fs : Links} {f : CFn} {p : C99Fn}
    {vs : List CVal} (h : SafeForC99 sigs f p = true) (links : Linked sigs cs fs)
    (args : Inputs f vs) : evalC99 fs p vs = observe (f.eval cs vs) := by
  simp only [SafeForC99, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, hs⟩ := h
  obtain ⟨_, ht⟩ := args
  exact (run_ok links hs _ ht).1

theorem evalC99_defined {sigs : List Sig} {cs : Callees} {fs : Links} {f : CFn} {p : C99Fn}
    {vs : List CVal} (h : SafeForC99 sigs f p = true) (links : Linked sigs cs fs)
    (args : Inputs f vs) : evalC99 fs p vs ≠ .ub := by
  rw [evalC99_refines h links args]
  cases f.eval cs vs <;> simp [observe]

namespace C99

variable {sigs : List Sig} {cs : Callees} {fs : Links} {f : CFn}

/-! Link the same earlier definitions as the source soundness theorems.
For the three scanners use their existing termination proofs. All other functions
return in one iteration. -/

def Total (cs : Callees) (f : CFn) : Prop :=
  ∀ {n vs}, Fits n (signature f).2.1 vs → ∃ v, f.eval cs vs = some v

theorem straight (links : Linked sigs cs fs) (hs : safe sigs f = true)
    (noLoop : f.body.hasAgain = false) : Total cs f := by
  intro n vs env
  simp only [safe, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨z, hz, _, ok⟩ := block_ok links f.body env (g := .empty) trivial (fun h => h) hs.2
  cases z with
  | inl w =>
    change Has n (.plain f.retTy) w at ok
    exact ⟨w, CFn.eval_of_inl _ _ _ _ (hs.1 ▸ env.types) hz (beq_iff_eq.mpr ok.ty)⟩
  | inr ws => exact absurd ok.1 (by simp [noLoop])

private theorem total_differ : Total [] differFn := by
  intro n vs h
  change Fits _ [.plain .table, .plain .table, .count, .plain .u64] _ at h
  repeat' first | cases ‹Fits _ _ _› | cases ‹Has _ _ _›
  exact ⟨_, differFn_sound _ _ _ _⟩

private theorem total_differOv : Total [] differOvFn := by
  intro n vs h
  change Fits _ [.plain .table, .plain .table, .plain .table, .count, .plain .u64] _ at h
  repeat' first | cases ‹Fits _ _ _› | cases ‹Has _ _ _›
  exact ⟨_, differOvFn_sound _ _ _ _ _⟩

private theorem total_differRest : Total [] differRestFn := by
  intro n vs h
  change Fits _ [.plain .table, .plain .table, .plain .table, .count, .plain .u64] _ at h
  repeat' first | cases ‹Fits _ _ _› | cases ‹Has _ _ _›
  exact ⟨_, differRestFn_sound _ _ _ _ _⟩

theorem empty : Linked [] [] [] := by
  intro name p r h
  contradiction

def entry (f : CFn) (fs : Links) := ((target f).name, evalC99 fs (target f))

def fresh (f : CFn) (ss : List Sig) := ss.all fun s => ident s.1 != ident f.name

theorem extend {sub : List Sig} {sc : Callees} {sf : Links}
    (links : Linked sigs cs fs) (inner : Linked sub sc sf)
    (hs : safe sub f = true) (ht : Total sc f) (hn : fresh f sigs = true) :
    Linked (signature f :: sigs) ((f.name, f.eval sc) :: cs) (entry f sf :: fs) := by
  intro name p r h n args ha
  simp only [signature, List.lookup_cons] at h
  by_cases eq : name = f.name
  · subst name
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨w, hw⟩ := ht ha
    obtain ⟨hc, hv⟩ := run_ok inner hs (UInt64.size+1) ha
    change evalC99 sf (target f) args = observe (f.eval sc args) at hc
    rw [hw] at hc
    exact ⟨_, _, w, by simp, by simp [entry, target], hw, hc, hv w hw⟩
  · simp only [beq_eq_false_iff_ne.mpr eq] at h
    have ne : ident name ≠ ident f.name := by
      have mem : (name, p, r) ∈ sigs := by
        obtain ⟨l, l', e, _⟩ := List.lookup_eq_some_iff.mp h
        simp [e]
      exact bne_iff_ne.mp (List.all_eq_true.mp hn _ mem)
    obtain ⟨a, b, w, ha, hb, e, e', ht⟩ := links h ha
    exact ⟨a, b, w, by simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr eq, ha],
      by simp only [entry, target, List.lookup_cons, beq_eq_false_iff_ne.mpr ne, hb], e, e', ht⟩

def baseFns := [differFn, differOvFn, leastFn, mostFn, verOkFn, unreadDataOkFn,
  chunkIdxFn, chunksOkFn]

def baseSigs := baseFns.map signature
def baseLinks := baseFns.map (fun f => entry f [])
def earlySigs := signature chunkBitFn :: baseSigs
def earlyLinks := entry chunkBitFn baseLinks :: baseLinks

private def distinct : List CFn → Bool
  | [] => true
  | f :: rest => fresh f (rest.map signature) && distinct rest

private theorem leaves (l : List CFn) (hd : distinct l = true)
    (hs : l.all (safe []) = true)
    (ht : ∀ f ∈ l, f.body.hasAgain = true → Total [] f) :
    Linked (l.map signature) (l.map fun f => (f.name, f.eval []))
      (l.map fun f => entry f []) := by
  induction l with
  | nil => exact empty
  | cons f l ih =>
    simp only [distinct, List.all_cons, Bool.and_eq_true, List.forall_mem_cons] at hd hs ht
    have tot : Total [] f := by
      cases h : f.body.hasAgain with
      | false => exact straight empty hs.1 h
      | true => exact ht.1 h
    exact extend (ih hd.2 hs.2 ht.2) empty hs.1 tot hd.1

theorem base_linked : Linked baseSigs earlyBaseCallees baseLinks := by
  apply leaves baseFns (by decide +kernel) (by decide +kernel)
  simp only [baseFns, List.forall_mem_cons]
  refine ⟨fun _ => total_differ, fun _ => total_differOv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact fun h => absurd h (by decide +kernel) | simp

theorem early_linked : Linked earlySigs earlyCallees earlyLinks := by
  have hs : safe baseSigs chunkBitFn = true := by decide +kernel
  exact extend base_linked base_linked hs (straight base_linked hs rfl) (by decide +kernel)

/-- Select precisely the environments used by CKernel's *_sound lemmas. -/
inductive Scope where
  | leaf | base | full

def scope (f : CFn) : Scope :=
  if safe [] f then .leaf
  else if f.name == chunkBitFn.name then .base else .full

def Scope.signatures : Scope → List Sig
  | .leaf => []
  | .base => baseSigs
  | .full => earlySigs

def Scope.source : Scope → Callees
  | .leaf => []
  | .base => earlyBaseCallees
  | .full => earlyCallees

def Scope.links : Scope → Links
  | .leaf => []
  | .base => baseLinks
  | .full => earlyLinks

theorem Scope.linked (s : Scope) : Linked s.signatures s.source s.links := by
  cases s with
  | leaf => exact empty
  | base => exact base_linked
  | full => exact early_linked

/-! Closed certificates. The parser is run on all bytes of each CHeader.emit.
The equality is ordered and includes every declaration, with local names
resolved to slots. The second conjunct checks every typed source/target pair. -/

def checked (f : CFn) := SafeForC99 (scope f).signatures f (target f)

def RoundTrip (h : CHeader) : Prop :=
  parseC99TranslationUnit h.emit = some (h.fns.map target) ∧
  h.fns.all checked = true

theorem early_roundtrip : RoundTrip earlyHeader := by
  unfold RoundTrip parseC99TranslationUnit
  rw [bytes_emit]
  decide +kernel

theorem token_roundtrip : RoundTrip tokenHeader := by
  unfold RoundTrip parseC99TranslationUnit
  rw [bytes_emit]
  decide +kernel

private theorem early_loops :
    ∀ f ∈ earlyHeader.fns, f.body.hasAgain = true → Total (scope f).source f := by
  simp only [earlyHeader, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first
    | exact fun h => absurd h (by decide +kernel)
    | exact fun _ => total_differ
    | exact fun _ => total_differOv
    | exact fun _ => total_differRest
    | simp

private theorem token_loops :
    ∀ f ∈ tokenHeader.fns, f.body.hasAgain = true → Total (scope f).source f := by
  have h : tokenHeader.fns.all (fun f => !f.body.hasAgain) = true := by decide +kernel
  intro f hf hl
  have := List.all_eq_true.mp h f hf
  simp [hl] at this

/-- Every parsed function paired with its source, including a positive return
witness. Neither UB nor fuel exhaustion is possible for these two headers. -/
def Verified (h : CHeader) : Prop :=
  parseC99TranslationUnit h.emit = some (h.fns.map target) ∧
    ∀ f ∈ h.fns, SafeForC99 (scope f).signatures f (target f) = true ∧
      ∀ vs, Inputs f vs → ∃ w, f.eval (scope f).source vs = some w ∧
        evalC99 (scope f).links (target f) vs = .ok w

private theorem verify {h : CHeader} (rt : RoundTrip h)
    (loops : ∀ f ∈ h.fns, f.body.hasAgain = true → Total (scope f).source f) :
    Verified h := by
  refine ⟨rt.1, ?_⟩
  intro f hf
  have hs := List.all_eq_true.mp rt.2 f hf
  have hsafe : safe (scope f).signatures f = true := (Bool.and_eq_true_iff.mp hs).2
  have ht : Total (scope f).source f := by
    cases he : f.body.hasAgain with
    | true => exact loops f hf he
    | false => exact straight (scope f).linked hsafe he
  refine ⟨hs, ?_⟩
  intro vs args
  obtain ⟨n, env⟩ := args
  obtain ⟨w, hw⟩ := ht env
  refine ⟨w, hw, ?_⟩
  rw [evalC99_refines hs (scope f).linked ⟨n, env⟩, hw]
  rfl

theorem early_verified : Verified earlyHeader := verify early_roundtrip early_loops
theorem token_verified : Verified tokenHeader := verify token_roundtrip token_loops

/-- Use a parsed definition directly, without choosing an index in the header. -/
theorem Verified.member {h : CHeader} {ps : List C99Fn} {p : C99Fn}
    (cert : Verified h) (parsed : parseC99TranslationUnit h.emit = some ps) (hp : p ∈ ps) :
    ∃ f ∈ h.fns, SafeForC99 (scope f).signatures f p = true ∧
      ∀ vs, Inputs f vs → ∃ w, f.eval (scope f).source vs = some w ∧
        evalC99 (scope f).links p vs = .ok w := by
  rw [cert.1, Option.some.injEq] at parsed
  subst ps
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
  exact ⟨f, hf, cert.2 f hf⟩

end C99

/-! Boundary checks. The examples separate the strict target semantics from
source masking and eager evaluation, and exercise an unparenthesized expression. -/

namespace C99

private def badShift : Expr := .bin .shl (.ull 1) (.ull 64)
private def badIndex : Expr := .index (.slot 0) (.ull 0)

example : expr [] [] badShift = .ub := by rfl
example : expr [] [.table ByteArray.empty] badIndex = .ub := by rfl
example : expr [] [] (.bin .land (.u 0) badShift) = .ok (.bool false) := by rfl
example : expr [] [] (.bin .lor (.u 1) badShift) = .ok (.bool true) := by rfl
example : expr [] [] (.cond (.u 0) badShift (.ull 9)) = .ok (.u64 9) := by rfl

example : step [] 2 [.u64 1, .u64 2]
    (.store 0 (.slot 1) (.store 1 (.slot 0) .next)) = .ok (.inr [.u64 2, .u64 2]) := by rfl

example : check [] [.plain .table, .count, .plain .u64] .empty
    (.loadWord (.var 0) (.var 2)) = none := by decide +kernel

example : (parseC99TranslationUnit
    "static inline uint64_t f(void) { return 1ULL << 2ULL + 3ULL * 4ULL & 7ULL; }").map
    (List.map C99Fn.body) = some [.ret (.bin .band
      (.bin .shl (.ull 1) (.bin .add (.ull 2) (.bin .mul (.ull 3) (.ull 4)))) (.ull 7))] := by
  decide +kernel

example : parseC99TranslationUnit
    "static inline uint64_t f(uint64_t i) { const uint64_t i = 2ULL; return i; }" = none := by
  decide +kernel

end C99


#trjitt_verify_axioms evalC99_refines
#trjitt_verify_axioms evalC99_defined
#trjitt_verify_axioms C99.early_roundtrip
#trjitt_verify_axioms C99.token_roundtrip
#trjitt_verify_axioms C99.Verified.member
#trjitt_verify_axioms C99.early_verified
#trjitt_verify_axioms C99.token_verified

end Trjitt.Decompile.CKernel

